**English** | [Italiano](README.it.md)

# Free will - the consequence argument and compatibilist replies

Status of the analysis: depth 3: 6 rows (criteria met on their own, of 6 rows: every premise sourced 6, objections and replies 6, calibrated against a published result 0); review: machine-checked; human review: none yet; peer review: none; breadth: not yet measured.

One domain of Tollens (see `README.md` for the method and the verdict types). Paths below are
relative to the repository root. Lean: `Proofs/FreeWill/Consequence.lean`, one block per row
(A0130-A0135); each row has a standalone snippet `free-will/snippets/<id>.lean` and a negative control
`free-will/controls/<id>_control.lean`.

The consequence argument for incompatibilism (van Inwagen 1983), in outline: if
determinism is true, our acts are the consequences of the laws of nature and of events in the
remote past; it is not up to us what went on before we were born, nor what the laws are; so the
consequences of these things are not up to us. Its modal form (the "third argument") uses an
operator N, "p, and no one has, or ever had, any choice about whether p", and two rules: Alpha
(from "necessarily p" infer N p) and Beta (from N p and N (p -> q) infer N q). Here the argument is
written first for any operator obeying the two rules; then N is given a semantics, in which the
published finding that Beta is invalid is reproduced as a countermodel; then the repair and two
compatibilist replies are written as alternative premise sets. A verdict says what follows from
which premises; it never says which side is right.

## Semantics of N

Worlds are a type, a proposition is a predicate on worlds, "necessarily p" is truth at every
world. In the choice semantics (A0131-A0133) each act open to the agent is related to the worlds
that may result from doing it (a relation between acts and worlds, Kripke-style); N p holds when p
is actually true and no open act guarantees that p is false, that is, every act has a possible
outcome where p holds. With exactly one outcome per act, N p says that p holds at the actual world
and at the outcome of every act. That is a normal box over the act outcomes only when the actual
world is among those outcomes: otherwise p can hold at every outcome and fail at the actual world,
so the box is true and N p false. A0132 proves Beta separately for the two readings, unique
outcomes and a normal box. The model has one agent: "no one" is read as "this agent", which is
enough for a countermodel. Lewis's reply (A0134) uses the closest world where an act is done, a
function of the act: a counterfactual "if the agent did a, then p" is true when p holds at that
world. The model of the conditional analysis (A0135) names one world, the closest where the agent
chooses to raise a hand, and checks that the agent raises it there; it gives no general
counterfactual semantics.

## The premise sets

| id | argument | verdict (Lean) | premise that decides |
|----|----------|----------------|----------------------|
| A0130 | The consequence argument (van Inwagen 1983, third argument): rule Alpha, rule Beta, N (remote past), N (laws), determinism (the remote past and the laws entail P) | VALID: N P, for any operator N obeying Alpha and Beta (`FW1_consequence_argument`); without Beta the coin model of A0131 satisfies every other premise and falsifies N P (`FW2_argument_countermodel`) | rule Beta, the target of the objection in A0131; the fixity of the laws, the target of the reply in A0134 |
| A0131 | McKay and Johnson 1996: N in the choice semantics; the coin example (the agent does not toss a coin; a toss may give heads or tails, and nothing the agent does settles which) | VALID: Alpha and Beta give agglomeration, from N p and N q infer N (p and q) (`FW2_alpha_beta_agglomeration`); VALID: Alpha holds when every act has an outcome (`FW2_alpha_valid`); INVALID: agglomeration (`FW2_agglomeration_countermodel`), Beta (`FW2_beta_countermodel`) and the argument of A0130 without Beta (`FW2_argument_countermodel`) | an act with more than one possible outcome (the toss); this objection to A0130 has the replies of A0132 and A0133 |
| A0132 | Reply on the incompatibilist side: N read with at most one outcome per act, or, as a separate reading, a normal box over one accessibility relation (the box drops the condition that p holds at the actual world) | VALID: Beta when each act has at most one possible outcome (`FW3_beta_valid_one_outcome`); VALID: Beta for a normal box, the K axiom (`FW3_beta_valid_box`) | whether every act settles its outcome: a chancy act, as in A0131, is where Beta fails |
| A0133 | The repair (Finch and Warfield 1998): rule Beta 2 (from N p and "necessarily p -> q" infer N q) and the joint premise N (remote past and laws) | VALID: Beta 2 in every choice model, chancy acts included (`FW4_beta2_valid`); VALID: the repaired argument (`FW4_repaired_argument`); INVALID: with N (remote past) and N (laws) taken one at a time in place of the joint premise (`FW4_separate_fixity_countermodel`) | the joint premise N (remote past and laws), which does not follow from the two separate premises without agglomeration; this is the reply to the objection of A0131 |
| A0134 | Lewis 1981, compatibilist reply: a local miracle just before the act; the weak sense (able to act so that a law would have been broken) and the strong sense (able to break a law, or to do something that causes a breaking) | CONSISTENT: determinism, a fixed remote past, no act that breaks a law (the laws fixed in the strong sense), and an agent able in the weak sense to act so that P would be false; the laws are not fixed in the weak sense (`FW5_local_miracle_model`); VALID (the incompatibilist's answer): with the bridge premise "an act whose closest world breaks a law is or causes a breaking" the strong fixity gives the weak one, and no act would make P false (`FW5_bridge_restores`) | the bridge premise from the strong to the weak sense: the reply rejects it, the answer needs it |
| A0135 | The conditional analysis (Moore 1912, Ayer 1954): "able to do otherwise" read as "would have done otherwise if they had chosen to"; Lehrer's objection (1968) | CONSISTENT: a past that entails that the agent does not raise a hand, with the agent choosing to raise it and raising it at the one designated closest world (`FW6_conditional_model`); INCONSISTENT (the objection): the analysis, the conditional, "one is able to do only what one is able to choose" and an agent unable to choose (`FW6_lehrer_objection`); CONSISTENT: the same set without the premise about choosing (`FW6_analysis_model`) | "one is able to do only what one is able to choose", which the objection adds and the analysis does not grant |

### Premises in words and their sources

- **Alpha, Beta, the fixity of the past and of the laws, determinism (A0130)**: van Inwagen 1983
  (F0160), chapter 3, the third argument, as it is standardly stated in the literature that discusses
  it. Determinism is the thesis that the remote past and the laws together entail every truth; the
  two fixity premises are the incompatibilist's.
- **Agglomeration and the coin (A0131)**: McKay and Johnson 1996 (F0161). Agglomeration is the rule
  "from N p and N q infer N (p and q)"; the coin example is theirs. The choice semantics of N is the
  reading under which their example is stated (no available act guarantees not-p); it is a
  definition of this page, not a quotation.
- **Box reading (A0132)**: a definition of this page (a Kripke box over one relation); it shows
  which property of the acts the coin countermodel uses.
- **Beta 2 and the joint premise (A0133)**: Finch and Warfield 1998 (F0162), as the rule is
  standardly stated: from N p and "necessarily, p -> q" infer N q.
- **Local miracle, weak and strong sense, bridge (A0134)**: Lewis 1981 (F0163). The bridge premise is
  the incompatibilist's step from the weak to the strong sense that Lewis rejects; its wording here
  is this page's. The remote past and the laws in the model are illustrative (two worlds).
- **Conditional analysis, Lehrer's objection (A0135)**: Moore 1912 (F0164), Ayer 1954 (F0165), Lehrer
  1968 (F0166); the agent unable to choose is Lehrer's kind of case (a pathological aversion).

None of the works named above was read for this page: their positions are written as the
literature on the consequence argument standardly reports them, and the exact wording of a rule in
its source may differ. No quotation is used.

## Comparison with the published finding

- **McKay and Johnson 1996** (F0161). A0131 reproduces their finding as it is reported: Alpha and Beta
  give agglomeration, and in the coin example agglomeration fails, so Beta is invalid under a reading
  of N on which the example works. The paper was not read for this page, so the comparison is with
  the reported result, not with the paper; it is not counted as a calibration.

## What core Lean cannot express faithfully

- **Counterfactuals.** A0134 uses one closest world per act and A0135 one designated world; a Lewis-Stalnaker semantics with
  similarity orderings and ties is not formalized, and nor is Lewis's argument that a divergence
  miracle makes the closest world closer than one with a different past.
- **"No one" and time.** The model has one agent and no time index; "has, or ever had" is read as
  "has". A version with many agents quantifies over them the same way.
- **Other replies.** Beta 2 has its own critics (counterexamples in the later literature) and there
  are other compatibilist replies (Frankfurt cases, the new dispositionalism); they are not
  formalized here.

## How to verify

```
bash verify.sh                          # all tables, the free will table among them
lean free-will/snippets/A0131.lean      # one row
lake build                              # the whole library, Proofs/FreeWill/Consequence.lean included
```
