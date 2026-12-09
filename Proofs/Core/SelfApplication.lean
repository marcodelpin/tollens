/-
  Core - self-application.

  A thesis that denies a status to every member of a class (every interpretation is untrue,
  every proposition of philosophy is nonsensical) is itself a claim. If it belongs to the
  class it speaks about and is also held to have the status it denies, the thesis refutes
  itself (`self_application`). This is the shape of the self-refutation objection to strong
  perspectivism (A0061) and of the objection that the Tractatus, by its own criterion of sense,
  declares its own propositions nonsensical (A0079).

  Two ways out, each a consistent model: the thesis is not in its own scope
  (`exempt_model`), or it does not claim for itself the status it denies
  (`without_status_model`). Which way out a given author takes is a question about the text,
  not about logic.
-/

namespace Core.SelfApplication

/-- A thesis in its own scope that claims the status it denies to its scope: False. `norm`:
    no member of `scope` has `status`; `in_scope`: the thesis is a member; `has_status`:
    the thesis has the status. -/
theorem self_application {C : Type} (scope status : C -> Prop) (self : C)
    (norm : forall c, scope c -> Not (status c))
    (in_scope : scope self) (has_status : status self) : False :=
  norm self in_scope has_status

/-- Way out 1: the thesis is outside its own scope. One claim, the thesis, not in the scope
    and with the status; the norm holds vacuously. -/
theorem exempt_model :
    (forall c : Unit, (fun (_ : Unit) => False) c -> Not ((fun (_ : Unit) => True) c)) /\
    Not ((fun (_ : Unit) => False) ()) /\ (fun (_ : Unit) => True) () :=
  And.intro (fun _ h => h.elim) (And.intro (fun h => h) trivial)

/-- Way out 2: the thesis is in its own scope and does not have the status. One claim, the
    thesis, in the scope and without the status; the norm holds. -/
theorem without_status_model :
    (forall c : Unit, (fun (_ : Unit) => True) c -> Not ((fun (_ : Unit) => False) c)) /\
    (fun (_ : Unit) => True) () /\ Not ((fun (_ : Unit) => False) ()) :=
  And.intro (fun _ _ h => h) (And.intro trivial (fun h => h))

end Core.SelfApplication
