#!/usr/bin/env bash
# verify.sh - re-check every row (every argument id of ids.tsv) with Lean, from a clean checkout.
#
# For each argument id of ids.tsv (A0001, A0002, ...), table by table: positions (abortion), classic
# arguments (classics), economics (economics), social choice (social-choice), vagueness (vagueness), end
# of life (end-of-life), free will (free-will), court rulings (rulings), animal ethics (animal-ethics),
# opposing editorials (editorials), is and ought (is-ought), personal
# identity (personal-identity), what we can know (knowledge),
# the socialist calculation debate (calculation);
# <topic> is the directory of the id's table:
#   <topic>/snippets/<id>.lean           standalone Lean file (core only): MUST compile, no error, no sorry,
#                                one `#print axioms` report per `#print axioms` command, and only the
#                                axioms in AXIOM_ALLOW (no sorryAx, no project axiom)
#   <topic>/controls/<id>_control.lean   negative control: the "twin" part before the first "-- CONTROL" marker
#                                MUST exist and compile with no sorry; EVERY control block MUST FAIL,
#                                and fail for the intended reason: each error in it must be a proof
#                                failure (unsolved goals, type mismatch, a tactic that failed, omega or
#                                decide refuting the goal). An error of another class (unknown
#                                identifier, unknown field, syntax or parse error, ...) means the block
#                                is malformed and the control counts as BAD-REASON, not REJECTED.
#                                The blocks themselves are listed in tools/controls.tsv: per id, each
#                                block label, the declaration it makes and the reason it must fail
#                                with (unsolved-goals, omega, decide, ...). A missing, extra or
#                                reordered block, or a block failing for another reason, counts as
#                                WRONG-REASON (`python3 tools/claims.py control`).
#                                The last column of tools/controls.tsv says what a block claims:
#                                `proof-only` (the published proof uses the premise; nothing about
#                                necessity) or `model:<declaration>` (a named model or countermodel,
#                                declared in the snippet or the control, `@<id>` for another row's
#                                snippet). `python3 tools/claims.py control-claims` fails on a model
#                                that is not declared, on a marker that speaks of a model or of
#                                necessity in a proof-only block, and on a twin `X_twin` that states
#                                another property than its block `X_control`; it prints the count
#                                of blocks per class.
# Published claims (`python3 tools/claims.py rows`): every row of every table, in both languages,
# must be an argument id of ids.tsv in the same topic, every argument must be published once per
# table, and every Lean name or code a row cites must be declared in the row's snippet; a row with an
# empty id cell, a row cut off from its table, or a cited name declared nowhere also fails
# (docs/adr/0001-verifier-contract.md). The header of each snippet must match its row: `Check:`
# names the snippet's own path, a verdict cell holds a verdict keyword, and the header `Verdict:`
# equals the abortion verdict cell, or names the same verdict keywords as the cell of the other tables.
# Premise coverage (`python3 tools/claims.py coverage`, REPORT ONLY, never a failure): per topic, the
# hypotheses of the cited theorems whose names the English pages never mention.
# Copies (`python3 tools/claims.py copies-prepare/copies-compare`): every declaration of a snippet
# must have the same fully elaborated statement (pp.all) as the library declaration of the same name;
# definitions are compared with their body. This needs the library built (`lake build` first) and
# `lake` on PATH; SKIP_COPY_CHECK=1 skips it, and the run then ends with RESULT: PARTIAL, exit 3.
# Legal systems (`python3 tools/laws_check.py`): on abortion/LAWS.md and its Italian twin, a row with
# a verdict has a P-only verification cell, the census and summary counts match the table, the two
# editions carry the same labels and verification status, listed rows keep their qualified terms,
# and no reference to unpublished working documents remains.
# Quotations (`python3 tools/quotes.py`): on the topics it covers, every text in double quotation marks
# has its line in tools/quotes.tsv, so a changed word or a new quotation fails, and so does a label or a
# cut with no reason and a source that is not named beside the quotation; the other folders are counted,
# not checked. It uses no network: `--fetch` looks the words up in the sources, by hand.
# Sources (`python3 tools/sources.py`): on the topics it covers, every premise of the theorems of
# tools/ablation.tsv has a record in tools/premises.tsv that says what its comment says, every source id
# exists, and docs/sources.json and the tables of docs/SOURCES.md are the ones the records give.
# Unit tests (`python3 -m unittest tools/test_<name>.py`, every such file): the tests of the
# checkers, each failing on the mistake it was written for; among them the voice test: no page and
# no Lean comment tells a side which argument to use, and the withdrawn sentences stay withdrawn.
# Depth and review (`python3 tools/depth.py derive` and `lines`): the depth, review and status_note
# columns of ids.tsv must equal the values derived from the files, and each topic page (EN and IT)
# must open with the status line generated from them.
# The id registry is checked first (`python3 tools/ids.py check`: no duplicate id, no duplicate old
# code, every snippet and control file has an id, every id has its files); then the id lists
# taken from ids.tsv are checked against <topic>/snippets/ and <topic>/controls/: a file without an
# id, or an id without its two files, fails the run.
#
# Output: one line per id
#   <id> snippet=OK|FAIL control=REJECTED|ACCEPTED|TWIN-FAIL|TWIN-MISSING|BAD-REASON|WRONG-REASON axioms=<names|none|BAD:...>
# and a total per table. Exit status 0 only if every check passes.
# Needs bash, coreutils (sort, tr, cut, paste, head, wc, mktemp), grep, sed, awk, python3 (standard
# library only, for tools/ids.py and tools/claims.py), the `lean` binary of the toolchain in
# lean-toolchain (via elan) and, for the copy check only, `lake` with the library built (no Mathlib
# file is imported). On Windows: Git Bash or WSL.

export LC_ALL=C
cd "$(dirname "$0")" || exit 2
LEAN="${LEAN:-lean}"
if ! command -v "$LEAN" >/dev/null 2>&1; then
  if [ -x "$HOME/.elan/bin/lean" ]; then LEAN="$HOME/.elan/bin/lean"; else
    echo "verify.sh: lean not found (install elan, or set LEAN=/path/to/lean)" >&2; exit 2; fi
fi

# The rows come from ids.tsv (the id registry at the repository root): every element of kind
# "argument" (ids A0001, A0002, ...) is one row, and the directory of its path names its table.
# The tables are printed in this order; within a table the rows are in id order. What each table
# contains, and the old codes of its rows (L1..L9 and C1..C18, K1..K59, X1..X13, S1..S10, V1..V9; none for the later topics),
# is described in <topic>/README.md; `python3 tools/ids.py resolve <code>` maps an old code to its row.
[ -f ids.tsv ] || { echo "verify.sh: ids.tsv not found" >&2; exit 2; }
topic_ids() { awk -F'\t' -v T="$1/snippets/" 'NR > 1 && $2 == "argument" && index($4, T) == 1 { print $1 }' ids.tsv | sort; }
IDS=$(topic_ids abortion)
CLASSIC_IDS=$(topic_ids classics)
ECON_IDS=$(topic_ids economics)
SOC_IDS=$(topic_ids social-choice)
VAGUE_IDS=$(topic_ids vagueness)
EOL_IDS=$(topic_ids end-of-life)
FREEWILL_IDS=$(topic_ids free-will)
RULING_IDS=$(topic_ids rulings)
ANIMAL_IDS=$(topic_ids animal-ethics)
EDIT_IDS=$(topic_ids editorials)
ISOUGHT_IDS=$(topic_ids is-ought)
IDENTITY_IDS=$(topic_ids personal-identity)
KNOWLEDGE_IDS=$(topic_ids knowledge)
CALC_IDS=$(topic_ids calculation)
snip_ok=0; ctl_ok=0; total=0
all_ok=1

# The only axioms a snippet may depend on (README: none, or the standard three).
AXIOM_ALLOW="Classical.choice propext Quot.sound"
# Error classes that count as "the control failed for the intended reason": the statement could not
# be proved. Anything else (unknown identifier/constant/field, parse or syntax error, elaboration
# errors unrelated to the claim) makes the control BAD-REASON.
PROOF_FAIL_RE='^(unsolved goals|[Tt]ype mismatch|[Aa]pplication type mismatch|omega could not prove the goal|Tactic `[^`]+` (failed|proved that the proposition)|`?simp`? made no progress|failed$|linarith failed|decide failed|The rfl tactic failed)'

# --- the id registry (ids.tsv) must be consistent ---
PYTHON="${PYTHON:-python3}"
if ! command -v "$PYTHON" >/dev/null 2>&1; then
  echo "verify.sh: python3 not found (set PYTHON=/path/to/python3)" >&2; exit 2; fi
if ! idcheck=$("$PYTHON" tools/ids.py check 2>&1); then
  echo "ID-CHECK FAIL: tools/ids.py check:"; printf '%s\n' "$idcheck"; all_ok=0; fi

# --- the published tables must list exactly the checked rows, citing only what the snippet checks ---
if ! rowcheck=$("$PYTHON" tools/claims.py rows 2>&1); then
  printf '%s\n' "$rowcheck" | grep -v '^rows:'; all_ok=0; fi
# report only: the exit status and the output never change the result
"$PYTHON" tools/claims.py coverage 2>&1 || true

# --- what each control block claims: proof use only, or a named model (docs/adr/0001, rule 2) ---
if ! claimcheck=$("$PYTHON" tools/claims.py control-claims 2>&1); then all_ok=0; fi
printf '%s\n' "$claimcheck"

# --- the legal-systems page: verification levels, census, twins, terms, no internal references ---
if ! lawscheck=$("$PYTHON" tools/laws_check.py 2>&1); then all_ok=0; fi
printf '%s\n' "$lawscheck"

# --- quotations: every one of a covered topic has its line in the ledger (no network) ---
if ! quotecheck=$("$PYTHON" tools/quotes.py 2>&1); then all_ok=0; fi
printf '%s\n' "$quotecheck"

# --- sources: the comment of every premise of a covered topic says what its record says (no network) ---
if ! sourcecheck=$("$PYTHON" tools/sources.py 2>&1); then all_ok=0; fi
printf '%s\n' "$sourcecheck"

# --- unit tests of the checkers, voice included (no advice to a side, no withdrawn sentence) ---
ntests=0
for t in tools/test_*.py; do
  [ -f "$t" ] || continue
  ntests=$((ntests + 1))
  if ! unitcheck=$("$PYTHON" -m unittest "$t" 2>&1); then
    printf '%s\n' "$unitcheck" | tail -n 30; echo "UNIT-TEST FAIL: $t"; all_ok=0
  else
    # a file that runs no test (empty module, every test skipped, also from setUpClass) proves nothing
    ran=$(printf '%s\n' "$unitcheck" | tr -d '\r' | sed -n 's/^Ran \([0-9][0-9]*\) tests\{0,1\} in .*/\1/p' | tail -n 1)
    skipped=$(printf '%s\n' "$unitcheck" | tr -d '\r' | sed -n 's/^OK (.*skipped=\([0-9][0-9]*\).*/\1/p' | tail -n 1)
    if [ -z "$ran" ] || [ "$ran" -eq 0 ] || [ "${skipped:-0}" -ge "$ran" ]; then
      echo "UNIT-TEST FAIL: $t ran no test"; all_ok=0; fi
  fi
done
if [ "$ntests" -eq 0 ]; then echo "UNIT-TEST FAIL: no tools/test_*.py found"; all_ok=0
else echo "unit tests: $ntests file(s) run"; fi

# --- depth and review: ids.tsv holds the derived values, each topic page the generated status line ---
if ! depthcheck=$("$PYTHON" tools/depth.py derive 2>&1); then
  printf '%s\n' "$depthcheck"; all_ok=0; fi
if ! statuscheck=$("$PYTHON" tools/depth.py lines 2>&1); then
  printf '%s\n' "$statuscheck"; all_ok=0; fi

WORK=$(mktemp -d "${TMPDIR:-/tmp}/verify.XXXXXX") || exit 2
trap 'rm -rf "$WORK"' EXIT
"$PYTHON" tools/claims.py copies-prepare "$WORK" || { echo "COPY-CHECK FAIL: copies-prepare"; all_ok=0; }

# --- the ID lists must match the files exactly, each table in its own topic directory ---
TOPICS="abortion classics economics social-choice vagueness end-of-life free-will rulings animal-ethics editorials is-ought personal-identity knowledge calculation"
listed=$(printf '%s\n' $IDS $CLASSIC_IDS $ECON_IDS $SOC_IDS $VAGUE_IDS $EOL_IDS $FREEWILL_IDS $RULING_IDS $ANIMAL_IDS $EDIT_IDS $ISOUGHT_IDS $IDENTITY_IDS $KNOWLEDGE_IDS $CALC_IDS | sort)
dups=$(printf '%s\n' "$listed" | uniq -d | paste -sd' ' -)
if [ -n "$dups" ]; then echo "ID-CHECK FAIL: duplicate ids in ids.tsv: $dups"; all_ok=0; fi
for t in $TOPICS; do
  tl=$(printf '%s\n' $(topic_ids "$t") | sort | uniq)
  fs=$(ls "$t/snippets/" 2>/dev/null | sed -n 's/\.lean$//p' | sort)
  fc=$(ls "$t/controls/" 2>/dev/null | sed -n 's/_control\.lean$//p' | sort)
  for pair in "$t/snippets/:$fs" "$t/controls/:$fc"; do
    dir=${pair%%:*}; have=${pair#*:}
    extra=$(comm -13 <(printf '%s\n' "$tl") <(printf '%s\n' "$have" | sed '/^$/d') | paste -sd' ' -)
    miss=$(comm -23 <(printf '%s\n' "$tl") <(printf '%s\n' "$have" | sed '/^$/d') | paste -sd' ' -)
    [ -n "$extra" ] && { echo "ID-CHECK FAIL: files in $dir with no id of its table in ids.tsv: $extra"; all_ok=0; }
    [ -n "$miss" ] && { echo "ID-CHECK FAIL: ids with no file in $dir: $miss"; all_ok=0; }
  done
done

# --- no project axiom declarations anywhere in the Lean sources ---
projax=$(grep -rnE '^[[:space:]]*((private|protected|noncomputable|unsafe)[[:space:]]+)*axiom[[:space:]]' \
         --include='*.lean' Proofs Proofs.lean $(for t in $TOPICS; do printf '%s ' "$t/snippets" "$t/controls"; done) 2>/dev/null)
if [ -n "$projax" ]; then echo "AXIOM-CHECK FAIL: project axiom declarations:"; echo "$projax"; all_ok=0; fi

check_id() {
  id=$1; topic=$2
  total=$((total + 1))
  snip="$topic/snippets/$id.lean"; ctl="$topic/controls/${id}_control.lean"

  # the snippet is run once, as $WORK/<id>.lean: the file unchanged plus appended `#check`/`#print`
  # lines for the copy check, with --json (plain `lean` prints info messages without a position);
  # the messages of the snippet's own lines are turned back into plain text for the checks below
  nl=$(wc -l < "$snip" | tr -d ' ')
  "$LEAN" --json "$WORK/$id.lean" > "$WORK/$id.out" 2>&1; rc=$?
  out=$("$PYTHON" tools/claims.py lean-text "$WORK/$id.out" "$snip" "$((nl + 1))" | tr -d '\r')
  s=OK
  # a non-zero exit with no error at all (a crash, or an error only in the copy lines) is a failure
  [ "$rc" -ne 0 ] && ! printf '%s\n' "$out" | grep -Eq '^[^ ]+:[0-9]+:[0-9]+: error' && s=FAIL
  if printf '%s\n' "$out" | grep -Eq '^[^ ]+:[0-9]+:[0-9]+: error|declaration uses .sorry.'; then s=FAIL; fi
  # axioms: every `#print axioms` command must produce a report (a missing report is not "none")
  nprint=$(grep -c '^#print axioms' "$snip" 2>/dev/null); nprint=${nprint:-0}
  flat=$(printf '%s\n' "$out" | tr '\n' ' ')
  nrep=$(printf '%s\n' "$flat" | grep -oE 'depends on axioms: \[[^]]*\]|does not depend on any axioms' | wc -l | tr -d ' ')
  ax=$(printf '%s\n' "$flat" | grep -oE 'depends on axioms: \[[^]]*\]' | sed -E 's/.*\[(.*)\]/\1/' \
       | tr ',' '\n' | tr -d ' ' | sed '/^$/d' | sort -u | paste -sd, -)
  bad=$(printf '%s\n' "$ax" | tr ',' '\n' | sed '/^$/d' | while read -r a; do
          case " $AXIOM_ALLOW " in *" $a "*) ;; *) printf '%s ' "$a" ;; esac; done)
  if [ "$nprint" -eq 0 ] || [ "$nrep" -ne "$nprint" ]; then
    ax="BAD:reports=$nrep/$nprint"; s=FAIL
  elif [ -n "$bad" ]; then
    ax="BAD:$(printf '%s' "$bad" | sed 's/ $//; s/ /,/g')"; s=FAIL
  fi
  [ -z "$ax" ] && ax=none
  [ "$s" = OK ] && snip_ok=$((snip_ok + 1))

  cout=$("$LEAN" "$ctl" 2>&1); crc=$?
  printf '%s\n' "$cout" > "$WORK/$id.ctl.out"
  marks=$(grep -n '^-- CONTROL ' "$ctl" | cut -d: -f1)
  m1=$(printf '%s\n' "$marks" | head -1)
  # a twin = at least one declaration before the first marker
  twins=0
  [ -n "$m1" ] && twins=$(head -n $((m1 - 1)) "$ctl" \
    | grep -cE '^(@\[[^]]*\][[:space:]]*)?((private|protected|noncomputable)[[:space:]]+)*(theorem|lemma|def|example|instance|abbrev|structure|inductive)[[:space:]]')
  # one record per diagnostic: <line> TAB <E|S> TAB <first line of the message>
  diags=$(printf '%s\n' "$cout" | sed -nE \
    -e 's/^[^ ]+:([0-9]+):[0-9]+: error(\([^)]*\))?: ?(.*)$/\1\tE\t\3/p' \
    -e 's/^[^ ]+:([0-9]+):[0-9]+: warning(\([^)]*\))?: declaration uses .sorry..*$/\1\tS\tsorry/p')
  c=$(printf '%s\n' "$diags" | awk -F'\t' -v M="$marks" -v TW="$twins" -v RC="$crc" -v RE="$PROOF_FAIL_RE" '
        BEGIN { nm = split(M, m, "\n"); if (M == "") nm = 0 }
        $1 == "" { next }
        {
          ln = $1 + 0
          if (nm == 0 || ln < m[1] + 0) { twin = 1; next }
          if ($2 == "S") next
          for (k = nm; k >= 1; k--) if (ln >= m[k] + 0) {
            hit[k] = 1
            if ($3 !~ RE) badr[k] = 1
            break }
        }
        END {
          if (nm == 0) { print "ACCEPTED"; exit }
          if (TW + 0 == 0) { print "TWIN-MISSING"; exit }
          if (twin) { print "TWIN-FAIL"; exit }
          if (RC + 0 == 0) { print "ACCEPTED"; exit }
          for (k = 1; k <= nm; k++) if (!hit[k]) { print "ACCEPTED"; exit }
          for (k = 1; k <= nm; k++) if (badr[k]) { print "BAD-REASON"; exit }
          print "REJECTED" }')
  why=""
  if [ "$c" = REJECTED ]; then
    # a native Windows Python writes CRLF; command substitution keeps the \r, so strip it
    why=$("$PYTHON" tools/claims.py control "$id" "$ctl" "$WORK/$id.ctl.out" 2>&1 | tr -d '\r')
    [ "$why" = OK ] || c=WRONG-REASON
  fi
  [ "$c" = REJECTED ] && ctl_ok=$((ctl_ok + 1))
  printf '%s snippet=%s control=%s axioms=%s\n' "$id" "$s" "$c" "$ax"
  [ "$c" = WRONG-REASON ] && printf '    %s\n' "$why"
  if [ "$c" = BAD-REASON ]; then
    printf '%s\n' "$diags" | awk -F'\t' -v RE="$PROOF_FAIL_RE" '$2 == "E" && $3 !~ RE { print "    unexpected error class, line " $1 ": " $3 }'
  fi
}

for id in $IDS; do check_id "$id" abortion; done
echo "TOTAL $total positions: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0

echo
echo "== Classic arguments =="
snip_ok=0; ctl_ok=0; total=0
for id in $CLASSIC_IDS; do check_id "$id" classics; done
echo "TOTAL $total classic arguments: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0

echo
echo "== Economics and politics =="
snip_ok=0; ctl_ok=0; total=0
for id in $ECON_IDS; do check_id "$id" economics; done
echo "TOTAL $total economics items: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0

echo
echo "== Social choice =="
snip_ok=0; ctl_ok=0; total=0
for id in $SOC_IDS; do check_id "$id" social-choice; done
echo "TOTAL $total social choice items: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0

echo
echo "== Vagueness =="
snip_ok=0; ctl_ok=0; total=0
for id in $VAGUE_IDS; do check_id "$id" vagueness; done
echo "TOTAL $total vagueness items: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0

echo
echo "== End of life =="
snip_ok=0; ctl_ok=0; total=0
for id in $EOL_IDS; do check_id "$id" end-of-life; done
echo "TOTAL $total end-of-life items: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0
echo "== Free will =="
snip_ok=0; ctl_ok=0; total=0
for id in $FREEWILL_IDS; do check_id "$id" free-will; done
echo "TOTAL $total free will items: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0
echo "== Court rulings =="
snip_ok=0; ctl_ok=0; total=0
for id in $RULING_IDS; do check_id "$id" rulings; done
echo "TOTAL $total ruling items: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0
echo "== Animal ethics =="
snip_ok=0; ctl_ok=0; total=0
for id in $ANIMAL_IDS; do check_id "$id" animal-ethics; done
echo "TOTAL $total animal ethics items: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0
echo "== Editorials =="
snip_ok=0; ctl_ok=0; total=0
for id in $EDIT_IDS; do check_id "$id" editorials; done
echo "TOTAL $total editorial items: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0
echo "== Is and ought =="
snip_ok=0; ctl_ok=0; total=0
for id in $ISOUGHT_IDS; do check_id "$id" is-ought; done
echo "TOTAL $total is and ought items: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0
echo "== Personal identity =="
snip_ok=0; ctl_ok=0; total=0
for id in $IDENTITY_IDS; do check_id "$id" personal-identity; done
echo "TOTAL $total personal identity items: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0
echo "== What we can know =="
snip_ok=0; ctl_ok=0; total=0
for id in $KNOWLEDGE_IDS; do check_id "$id" knowledge; done
echo "TOTAL $total what we can know items: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0

echo "== The calculation debate =="
snip_ok=0; ctl_ok=0; total=0
for id in $CALC_IDS; do check_id "$id" calculation; done
echo "TOTAL $total calculation debate items: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
{ [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0

# --- every snippet declaration must be the library declaration it copies (elaborated, pp.all) ---
echo
echo "== Copies of the library =="
copy_skipped=0
if [ "${SKIP_COPY_CHECK:-0}" = 1 ]; then
  echo "COPY-CHECK SKIPPED (SKIP_COPY_CHECK=1)"; copy_skipped=1
elif ! command -v "${LAKE:-lake}" >/dev/null 2>&1 && [ ! -x "$HOME/.elan/bin/lake" ]; then
  echo "COPY-CHECK FAIL: lake not found (run \`lake build\` first, or set SKIP_COPY_CHECK=1)"; all_ok=0
else
  LAKE="${LAKE:-lake}"; command -v "$LAKE" >/dev/null 2>&1 || LAKE="$HOME/.elan/bin/lake"
  "$LAKE" env "$LEAN" --json "$WORK/Library.lean" > "$WORK/Library.out" 2>&1
  if ! copycheck=$("$PYTHON" tools/claims.py copies-compare "$WORK" 2>&1); then all_ok=0; fi
  printf '%s\n' "$copycheck"
fi

[ -n "${KEEP:-}" ] && { mkdir -p "$KEEP" && cp "$WORK"/*.out "$KEEP"/; }
if [ "$all_ok" -eq 1 ] && [ "$copy_skipped" -eq 1 ]; then
  echo "RESULT: PARTIAL (every check passed, the copy check was skipped)"; exit 3; fi
if [ "$all_ok" -eq 1 ]; then echo "RESULT: ALL VERIFIED"; exit 0; fi
echo "RESULT: FAILURES"; exit 1
