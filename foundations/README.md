**English** | [Italiano](README.it.md)

# Shared foundations - Proofs/Core/

Concepts that several arguments use are defined ONCE, in `Proofs/Core/`, with their basic lemmas;
the argument files import them instead of redefining them (`Proofs/Core.lean` imports them all).
The files on abortion and economics named below (`Debates/...`) are in the repository [tollens-debates](https://github.com/marcodelpin/tollens-debates),
which imports the same Core.

- `Proofs/Core/Verdicts.lean` - the verdict vocabulary as statement shapes: `Entails` (VALID),
  `Countermodel` (INVALID), `Inconsistent`, `Model` (CONSISTENT); one countermodel refutes the form,
  an inconsistent set entails anything (used by A0058 for classical explosion), a model refutes
  inconsistency.
- `Proofs/Core/Modal.lean` - possible worlds: `MProp`, `Property`, `Box`, `Dia`, `Valid`, the frame
  conditions (reflexive, symmetric, transitive, serial, universal) and the axioms they validate
  (K, T, B, 4, D; with the universal frame, necessary = true at every world). Used by Goedel (A0028, A0029),
  Descartes (A0039, A0040), Spinoza (A0041) and Aquinas (A0034, A0035). Also the scope distinction (necessity of
  the consequence is not necessity of the consequent, `consequence_not_consequent`), used by A0066-A0067.
- `Proofs/Core/Regress.lean` - well-foundedness ("no infinite regress"): minimal elements,
  irreflexivity, no infinite descending chain. Used by Aquinas (A0033-A0035), Hume against Paley (A0049) and
  Copleston's chain reading (A0070).
- `Proofs/Core/Descriptions.lean` - definite descriptions in a negative free logic (`Is`, `FEx`,
  `FreeDescLogic`, Description Theorems 1-3). Used by Anselm and Gaunilo (A0031, A0032) and the cogito (A0053).
- `Proofs/Core/Greater.lean` - "greater than": `NoneGreater`, `Connected`, `NoMaximum`, uniqueness of
  the maximal thing. Used by A0031, A0032. Also the classical form, with every member of the type counted:
  `Maximal`, `Unbounded`, and with no maximum nothing is maximal. Used by Leibniz's best possible
  world (A0043) and Leibniz against Voltaire (A0046).
- `Proofs/Core/Deontic.lean` - obligation and permission: the act reading (a primitive
  "permissible"/"prohibited", as in the abortion files and in Kant) and standard deontic logic on
  worlds, where a conflict of obligations is inconsistent only under the frame condition D.
- `Proofs/Core/Sufficiency.lean` - sufficient conditions (`Sufficient P Q`: every P is Q):
  transitivity, one case refutes a sufficiency claim, strengthening the condition keeps it,
  if "P and R" is insufficient, so is P alone. Used by the Chinese room (A0076-A0077), Turing (A0078) and
  the private language argument (A0085-A0086).
- `Proofs/Core/SelfApplication.lean` - a thesis that denies a status to every member of a class,
  itself a member and claiming that status, refutes itself (`self_application`); the two ways out
  (not in its own scope, or not claiming the status) each have a model. Used by Nietzsche's
  perspectivism (A0061) and the Tractatus (A0079).
- `Proofs/Core/Paraconsistent.lean` - Priest's LP: three values, t and b designated; explosion fails
  (p := b, q := f), disjunction introduction holds and disjunctive syllogism fails, without the
  value b no contradiction is designated. Moved from Hegel's file; used by Hegel (A0058) and the 1939
  lectures (A0081-A0082).
- `Proofs/Core/QuantifierShift.lean` - "every x has some y" does not give "some y for every x".
  The step of the Tertia via (A0034); one thinker for all thoughts in Lichtenberg's objection (A0054); one
  mother of all men in Russell's reply to Copleston (A0071).
- `Proofs/Core/Equivocation.lean` - one word, two predicates: invalid without a bridge premise,
  valid with it. Used by `Debates/Abortion/Abortion.lean` (A6), `Debates/Abortion/NotYetHuman.lean` (N5), Kant's first paralogism (A0055),
  `Debates/Abortion/Phase2UniversalRights.lean` (U1) and `Debates/Abortion/Phase2Equality.lean` (EQ3).
- `Proofs/Core/Diagonal.lean` - the diagonal argument: no map from the concepts on a type to the
  type keeps different concepts apart, and no family indexed by a type holds all its concepts.
  Used by Frege's Basic Law V and Russell's paradox (A0062) and by the typed reading (A0063).
- `Proofs/Core/Indiscernibles.lean` - indiscernibility relative to a family of qualities and the
  identity of indiscernibles (`Indiscernible`, `PII`): identicals are indiscernible; with "being
  identical to x" among the qualities the principle is trivial; two distinct indiscernibles refute
  it; with it a quality-preserving map moves nothing. Used by Leibniz and Clarke (A0072), Black's
  two spheres (A0073) and Socrates' argument in the Euthyphro (A0068: identicals are indiscernible).

Theorem names and statements did not change: where a lemma moved to Core (for example `wf_min`,
`desc_thm1`), the argument file keeps a theorem of the same name and statement whose proof is the Core
lemma. The snippets stay standalone: they inline the Core definitions they use.

The files that do not import Core define none of these concepts: the abortion files state their
moral premises with a primitive `Permissible` (the act reading of `Deontic.lean`, written inline) and
define `Homicide` once, in `Debates/Abortion/Definitions.lean` (`Debates/Abortion/NotYetHuman.lean` uses that definition); Condorcet (A0030)
is a computation; Pascal (A0050-A0052) compares expected values with an infinite top, a strict greatest
act rather than a maximal one; the intuitionistic logic of A0064-A0065 is its own calculus; the economics
file works on integers. Kant's file (A0036-A0038) keeps its own deontic vocabulary: `prohibited` is a
primitive of MAXIMS with the Formula of Universal Law as a premise about it, and K10's duties are
conditions on the chosen answer, not obligations over ideal worlds; replacing them by `Forbidden`
(defined from a primitive `Permissible` of acts) or by `Ob`/`Pm` would change the statements.
`Core/Examples.lean` (an appendix of first experiments) uses `Core.Modal.Box` for knowledge and the
profile of `Classics/Condorcet.lean`.
