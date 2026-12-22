**English** | [Italiano](0004-premise-ablation.it.md)

# ADR 0004 - Premises needed, idle, together: what the ablation tool may say

- Status: accepted
- Date: 2026-12-22
- Scope: `tools/Ablation.lean`, `tools/ablation.tsv`, `tools/ablation-report.tsv`, `docs/PREMISES.md`
- Refines: [ADR 0001](0001-verifier-contract.md)

## Context

A VALID verdict says that the conclusion follows. It does not say that the premises can hold together:
from premises that contradict each other anything follows. A negative control says that the published
proof uses a premise; ADR 0001 forbids it to say more. An earlier attempt to report on both points read the
statements as text. It missed hypotheses inside structures, instances and quantified conclusions, and
took names of theorems for models. It was not released.

## Decision

1. **The statement is read from the elaborated library**, not from the source. The premises are its
   hypotheses, those of a quantified conclusion and the fields of a structure included. For a row whose
   verdict is INCONSISTENT and whose theorem ends in "not X", the parts of X are premises too.
2. **The theorems of a row are listed**, in `tools/ablation.tsv`. They are not guessed from the verdict.
   The word beside a theorem is that of the theorem: a row called INCONSISTENT can rest on a VALID lemma. A
   theorem listed INCONSISTENT whose premises have a model is an error in the list, and the tool fails.
3. **The search is not trusted.** A model or a proof counts only when Lean's kernel has accepted it, on
   the three standard axioms alone. A model says: these premises hold, and (without one of
   them) this conclusion fails.
4. **The words**, none of which is a verdict:

| word | what it says | what stands behind it |
|---|---|---|
| NEEDED | the other premises do not entail the conclusion | a checked model |
| IDLE | the other premises entail the conclusion | a checked proof |
| TOGETHER | all the premises can hold | a checked model |
| CONTRADICTORY | the premises cannot all hold | a checked proof |
| UNKNOWN | nothing: no model with up to `k` elements per type, no proof found | the bounds of the search |
| OUT OF REACH | nothing: the search cannot put the question | the reason, in the report |

5. **The five verdict words do not change**, and the tool changes no verdict. A finding on a row is
   read by a person, who decides whether the page has to say something.
6. **The report is committed**, and the CI fails when the library gives another one.

## Limits

- NEEDED is relative to the statement as formalized and to the other premises listed with it. It does not
  say that an author could not do with a weaker premise.
- IDLE is judged one premise at a time and in classical logic: of two premises that repeat each other each
  is IDLE, and both cannot be dropped. In a row about intuitionistic logic a premise such as "Q or not Q"
  is IDLE here, although the row is about doing without excluded middle.
- TOGETHER says that the premises do not contradict each other. It does not say that they are true, nor
  that the model resembles the world: many models have one element.
- Every type variable gets from 1 to 3 elements, and a search stops after a fixed number of steps. A
  number is tried on 0, 1, 2 and the numbers of the statement with their neighbours. A quantifier over
  all the numbers, lists, functions of functions and inductive predicates are OUT OF REACH, and so is a
  model that was found but whose check the tool cannot write.
- For a field of a structure, and for a part of X in "not X", only the check case by case is tried, never
  the general search for a proof. There "no proof found" means that the general search was not tried.
- The tool checks that a premise left out does not hold in the model found without it, since the theorem
  is proved. This catches a statement read wrongly, where the check can be written.

## Consequences

A row that needs an answer the tool does not give keeps its model written by hand. A new row
needs its lines in `tools/ablation.tsv`, and the report generated again:
`ABLATION_OUT=. lake env lean tools/Ablation.lean`.
