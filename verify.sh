#!/usr/bin/env bash
# verify.sh - re-check every row (every argument id of ids.tsv) with Lean, from a clean checkout.
#
# For each argument id of ids.tsv (A0001, A0002, ...), topic by topic in the order of topics.tsv;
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
# equals the verdict cell (a topic whose table is `positions` in topics.tsv), or names the same
# verdict keywords as the cell (`standard`).
# Premise coverage (`python3 tools/claims.py coverage`, REPORT ONLY, never a failure): per topic, the
# hypotheses of the cited theorems whose names the English pages never mention.
# Copies (`python3 tools/claims.py copies-prepare/copies-compare`): every declaration of a snippet
# must have the same fully elaborated statement (pp.all) as the library declaration of the same name;
# definitions are compared with their body. This needs the library built (`lake build` first) and
# `lake` on PATH; SKIP_COPY_CHECK=1 skips it, and the run then ends with RESULT: PARTIAL, exit 3.
# Legal systems (`python3 tools/laws_check.py`): on the pages that the column `laws` of topics.tsv
# names, and their Italian twins, a row with a verdict has a P-only verification cell, the census and summary counts match the table, the two
# editions carry the same labels and verification status, listed rows keep their qualified terms,
# and no reference to unpublished working documents remains.
# Quotations (`python3 tools/quotes.py`): on the topics it covers, every text in double quotation marks
# has its line in tools/quotes.tsv, and every source used has its copy in tools/source-copies.tsv, so a
# changed word or a new quotation fails, and so does a label or a cut with no reason and a source that is not named beside the quotation; the other folders are counted,
# not checked. It uses no network: `--fetch` looks the words up in the sources, by hand.
# Sources (`python3 tools/sources.py`): on the topics it covers, every premise of the theorems of
# tools/ablation.tsv has a record in tools/premises.tsv that says what its comment says, every source id
# exists, and docs/sources.json and the tables of docs/SOURCES.md are the ones the records give.
# Steps (`python3 tools/steps.py`): when tools/steps.tsv exists, each of its lines says whose step an INVALID theorem
# is about; every row that opens with INVALID has its lines, the text named is on record, the theorem in which the
# conclusion follows is in the ablation report, and docs/STEPS.md and its twin are the ones the table gives. The
# reading of the passage is not checked (docs/adr/0009-whose-step.md).
# Maps (`python3 tools/map.py`): for a topic whose column `map` of topics.tsv names its map.tsv, every
# premise and conclusion of the listed theorems has a row, a clash is a theorem that Lean proved
# INCONSISTENT, every answered switch state has a proof or a model behind it, and MAP.md, its Italian
# twin, map.argdown and docs/map.json are the ones the data give (docs/adr/0007-debate-map.md). When a file map-parts.tsv
# stands beside map.tsv, every theorem of the map has its card in one part, and the pages MAP-<part>.md are checked too.
# Same form (`tools/SameForm.lean`): when tools/same-form.tsv exists, Lean reads every two premises that a map
# counts as one and says whether one becomes the other by renaming variables; the file must be what it says.
# It runs with the copy check, and SKIP_COPY_CHECK=1 skips it too. The meaning is not checked.
# Unit tests (`python3 -m unittest tools/test_<name>.py`, every such file): the tests of the
# checkers, each failing on the mistake it was written for; among them the voice test: no page and
# no Lean comment tells a side which argument to use, and the withdrawn sentences stay withdrawn.
# Topics (`python3 tools/topics.py check`), the first step: topics.tsv, the folders, the pages, the
# library and ids.tsv agree; a folder with snippets/ and no row in topics.tsv fails. This script
# names no topic.
# Depth and review (`python3 tools/depth.py derive` and `lines`): the depth, review and status_note
# columns of ids.tsv must equal the values derived from the files, and each topic page (EN and IT)
# must open with the status line generated from them.
# The id registry comes next (`python3 tools/ids.py check`: no duplicate id, no duplicate old
# code, every snippet and control file has an id, every id has its files); then the id lists
# taken from ids.tsv are checked against <topic>/snippets/ and <topic>/controls/: a file without an
# id, or an id without its two files, fails the run.
#
# Another repository can use this one as its engine, as a Lake dependency: from the root of that
# repository, `bash .lake/packages/tollens/verify.sh`. The content (topics.tsv, repo.tsv, ids.tsv,
# the topics, the library, the tables in tools/) is that of the current directory when it holds
# topics.tsv, else that of the folder of this file; TOLLENS_ROOT names another one. The tools are
# always those beside this file. The unit tests of the engine then run on the engine, and those of
# the other repository (its own tools/test_*.py, and the list tools/ablation.tsv) on its content.
#
# Output: one line per id
#   <id> snippet=OK|FAIL control=REJECTED|ACCEPTED|TWIN-FAIL|TWIN-MISSING|BAD-REASON|WRONG-REASON axioms=<names|none|BAD:...>
# and a total per table. Exit status 0 only if every check passes.
# Needs bash, coreutils (sort, tr, cut, paste, head, wc, mktemp), grep, sed, awk, python3 (standard
# library only, for tools/ids.py and tools/claims.py), the `lean` binary of the toolchain in
# lean-toolchain (via elan) and, for the copy check only, `lake` with the library built (no Mathlib
# file is imported). On Windows: Git Bash or WSL.

export LC_ALL=C
ENGINE=$(cd "$(dirname "$0")" && pwd) || exit 2
TOOLS="$ENGINE/tools"
if [ -n "${TOLLENS_ROOT:-}" ]; then cd "$TOLLENS_ROOT" || exit 2
elif [ ! -f topics.tsv ]; then cd "$ENGINE" || exit 2; fi
# from here on the current directory is the root, for the tools too
unset TOLLENS_ROOT
[ -f topics.tsv ] || { echo "verify.sh: topics.tsv not found in $PWD" >&2; exit 2; }
LEAN="${LEAN:-lean}"
if ! command -v "$LEAN" >/dev/null 2>&1; then
  if [ -x "$HOME/.elan/bin/lean" ]; then LEAN="$HOME/.elan/bin/lean"; else
    echo "verify.sh: lean not found (install elan, or set LEAN=/path/to/lean)" >&2; exit 2; fi
fi

# The rows come from ids.tsv (the id registry at the repository root): every element of kind
# "argument" (ids A0001, A0002, ...) is one row, and the directory of its path names its table.
# The tables are printed in the order of topics.tsv; within a table the rows are in id order. What
# each table contains is described in its page; `python3 tools/ids.py resolve <code>` maps an old code
# to its row.
[ -f ids.tsv ] || { echo "verify.sh: ids.tsv not found" >&2; exit 2; }
topic_ids() { awk -F'\t' -v T="$1/snippets/" 'NR > 1 && $2 == "argument" && index($4, T) == 1 { print $1 }' ids.tsv | sort; }
# the rows of topics.tsv, without its header (columns: the docstring of tools/topics.py)
topic_rows() { tr -d '\r' < topics.tsv | awk 'NF && seen++'; }
TOPICS=$(topic_rows | cut -f1)
LIBRARY=$(topic_rows | cut -f2 | sed -n '1s,/.*,,p')
snip_ok=0; ctl_ok=0; total=0
all_ok=1

# The only axioms a snippet may depend on (README: none, or the standard three).
AXIOM_ALLOW="Classical.choice propext Quot.sound"
# Error classes that count as "the control failed for the intended reason": the statement could not
# be proved. Anything else (unknown identifier/constant/field, parse or syntax error, elaboration
# errors unrelated to the claim) makes the control BAD-REASON.
PROOF_FAIL_RE='^(unsolved goals|[Tt]ype mismatch|[Aa]pplication type mismatch|omega could not prove the goal|Tactic `[^`]+` (failed|proved that the proposition)|`?simp`? made no progress|failed$|linarith failed|decide failed|The rfl tactic failed)'

PYTHON="${PYTHON:-python3}"
if ! command -v "$PYTHON" >/dev/null 2>&1; then
  echo "verify.sh: python3 not found (set PYTHON=/path/to/python3)" >&2; exit 2; fi

# --- the topics: topics.tsv, the folders, the pages, the library and ids.tsv must agree ---
if ! topiccheck=$("$PYTHON" "$TOOLS/topics.py" check 2>&1); then
  printf '%s\n' "$topiccheck"; all_ok=0; fi

# --- the id registry (ids.tsv) must be consistent ---
if ! idcheck=$("$PYTHON" "$TOOLS/ids.py" check 2>&1); then
  echo "ID-CHECK FAIL: tools/ids.py check:"; printf '%s\n' "$idcheck"; all_ok=0; fi

# --- the published tables must list exactly the checked rows, citing only what the snippet checks ---
if ! rowcheck=$("$PYTHON" "$TOOLS/claims.py" rows 2>&1); then
  printf '%s\n' "$rowcheck" | grep -v '^rows:'; all_ok=0; fi
# report only: the exit status and the output never change the result
"$PYTHON" "$TOOLS/claims.py" coverage 2>&1 || true

# --- what each control block claims: proof use only, or a named model (docs/adr/0001, rule 2) ---
if ! claimcheck=$("$PYTHON" "$TOOLS/claims.py" control-claims 2>&1); then all_ok=0; fi
printf '%s\n' "$claimcheck"

# --- the legal-systems page: verification levels, census, twins, terms, no internal references ---
if ! lawscheck=$("$PYTHON" "$TOOLS/laws_check.py" 2>&1); then all_ok=0; fi
printf '%s\n' "$lawscheck"

# --- quotations: every one of a covered topic has its line in the ledger (no network) ---
if ! quotecheck=$("$PYTHON" "$TOOLS/quotes.py" 2>&1); then all_ok=0; fi
printf '%s\n' "$quotecheck"

# --- sources: the comment of every premise of a covered topic says what its record says (no network) ---
if ! sourcecheck=$("$PYTHON" "$TOOLS/sources.py" 2>&1); then all_ok=0; fi
printf '%s\n' "$sourcecheck"

# --- steps: whose step it is when a conclusion does not follow; no tools/steps.tsv, nothing to do ---
if ! stepcheck=$("$PYTHON" "$TOOLS/steps.py" 2>&1); then all_ok=0; fi
printf '%s\n' "$stepcheck"

# --- maps: the page of a debate is the one its theorems give; no topic with a map, nothing to do ---
if ! mapcheck=$("$PYTHON" "$TOOLS/map.py" 2>&1); then all_ok=0; fi
printf '%s\n' "$mapcheck"

# --- unit tests of the checkers, voice included (no advice to a side, no withdrawn sentence) ---
ntests=0
# unit_test <folder it runs in> <name to print> <argument of unittest>
unit_test() {
  ntests=$((ntests + 1))
  if ! unitcheck=$(cd "$1" && PYTHONPATH="$TOOLS${PYTHONPATH:+:$PYTHONPATH}" "$PYTHON" -m unittest "$3" 2>&1); then
    printf '%s\n' "$unitcheck" | tail -n 30; echo "UNIT-TEST FAIL: $2"; all_ok=0
  else
    # a file that runs no test (empty module, every test skipped, also from setUpClass) proves nothing
    ran=$(printf '%s\n' "$unitcheck" | tr -d '\r' | sed -n 's/^Ran \([0-9][0-9]*\) tests\{0,1\} in .*/\1/p' | tail -n 1)
    skipped=$(printf '%s\n' "$unitcheck" | tr -d '\r' | sed -n 's/^OK (.*skipped=\([0-9][0-9]*\).*/\1/p' | tail -n 1)
    if [ -z "$ran" ] || [ "$ran" -eq 0 ] || [ "${skipped:-0}" -ge "$ran" ]; then
      echo "UNIT-TEST FAIL: $2 ran no test"; all_ok=0; fi
  fi
}
for t in "$TOOLS"/test_*.py; do
  [ -f "$t" ] && unit_test "$ENGINE" "tools/${t##*/}" "tools/${t##*/}"
done
if [ "$ntests" -eq 0 ]; then echo "UNIT-TEST FAIL: no tools/test_*.py found"; all_ok=0
else echo "unit tests: $ntests file(s) run"; fi
# another repository: its own tests, and the list of theorems of the ablation, on its content
if ! [ "$ENGINE" -ef . ]; then
  ntests=0
  unit_test . "test_ablation on this repository" test_ablation
  for t in tools/test_*.py; do
    [ -f "$t" ] && unit_test . "$t (this repository)" "$t"
  done
  echo "unit tests of this repository: $ntests file(s) run"
fi

# --- depth and review: ids.tsv holds the derived values, each topic page the generated status line ---
if ! depthcheck=$("$PYTHON" "$TOOLS/depth.py" derive 2>&1); then
  printf '%s\n' "$depthcheck"; all_ok=0; fi
if ! statuscheck=$("$PYTHON" "$TOOLS/depth.py" lines 2>&1); then
  printf '%s\n' "$statuscheck"; all_ok=0; fi

WORK=$(mktemp -d "${TMPDIR:-/tmp}/verify.XXXXXX") || exit 2
trap 'rm -rf "$WORK"' EXIT
"$PYTHON" "$TOOLS/claims.py" copies-prepare "$WORK" || { echo "COPY-CHECK FAIL: copies-prepare"; all_ok=0; }

# --- the ID lists must match the files exactly, each table in its own topic directory ---
listed=$(for t in $TOPICS; do topic_ids "$t"; done | sort)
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
         --include='*.lean' "$LIBRARY" "$LIBRARY.lean" $(for t in $TOPICS; do printf '%s ' "$t/snippets" "$t/controls"; done) 2>/dev/null)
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
  out=$("$PYTHON" "$TOOLS/claims.py" lean-text "$WORK/$id.out" "$snip" "$((nl + 1))" | tr -d '\r')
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
    why=$("$PYTHON" "$TOOLS/claims.py" control "$id" "$ctl" "$WORK/$id.ctl.out" 2>&1 | tr -d '\r')
    [ "$why" = OK ] || c=WRONG-REASON
  fi
  [ "$c" = REJECTED ] && ctl_ok=$((ctl_ok + 1))
  printf '%s snippet=%s control=%s axioms=%s\n' "$id" "$s" "$c" "$ax"
  [ "$c" = WRONG-REASON ] && printf '    %s\n' "$why"
  if [ "$c" = BAD-REASON ]; then
    printf '%s\n' "$diags" | awk -F'\t' -v RE="$PROOF_FAIL_RE" '$2 == "E" && $3 !~ RE { print "    unexpected error class, line " $1 ": " $3 }'
  fi
}

# --- one section per row of topics.tsv, read on descriptor 3: Lean keeps the standard input ---
while IFS=$'\t' read -r t _ _ _ heading noun _ <&3; do
  [ "$heading" = - ] || { echo; echo "== $heading =="; }
  snip_ok=0; ctl_ok=0; total=0
  for id in $(topic_ids "$t"); do check_id "$id" "$t"; done
  echo "TOTAL $total $noun: snippets OK $snip_ok/$total, controls REJECTED $ctl_ok/$total"
  { [ "$snip_ok" -eq "$total" ] && [ "$ctl_ok" -eq "$total" ]; } || all_ok=0
done 3< <(topic_rows)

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
  if ! copycheck=$("$PYTHON" "$TOOLS/claims.py" copies-compare "$WORK" 2>&1); then all_ok=0; fi
  printf '%s\n' "$copycheck"
fi

# --- the premises that the maps count as one: tools/same-form.tsv is what Lean says of their form ---
# (it needs the built library too; without the file the maps say that the form is not checked)
if [ -f tools/same-form.tsv ] && [ "$copy_skipped" -eq 1 ]; then
  echo "SAME-FORM SKIPPED (SKIP_COPY_CHECK=1)"
elif [ -f tools/same-form.tsv ]; then
  if ! entry=$("$PYTHON" "$TOOLS/lean_entry.py" SameForm 2>&1); then
    printf '%s\n' "$entry"; echo "SAME-FORM FAIL: tools/lean_entry.py"; all_ok=0
  elif ! formcheck=$(env -u SAME_FORM_OUT "${LAKE:-lake}" env "$LEAN" "$(printf '%s' "$entry" | tr -d '\r')" 2>&1); then
    printf '%s\n' "$formcheck"; echo "SAME-FORM FAIL: tools/same-form.tsv"; all_ok=0
  else
    printf '%s\n' "$formcheck" | grep 'same form:'
  fi
fi

[ -n "${KEEP:-}" ] && { mkdir -p "$KEEP" && cp "$WORK"/*.out "$KEEP"/; }
if [ "$all_ok" -eq 1 ] && [ "$copy_skipped" -eq 1 ]; then
  echo "RESULT: PARTIAL (every check passed, the copy check was skipped)"; exit 3; fi
if [ "$all_ok" -eq 1 ]; then echo "RESULT: ALL VERIFIED"; exit 0; fi
echo "RESULT: FAILURES"; exit 1
