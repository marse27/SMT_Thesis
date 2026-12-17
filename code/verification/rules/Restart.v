From Stdlib Require Import Relations.

From RocqSAT Require Import CNF.
From RocqSAT Require Import Assignment.
From RocqSAT Require Import Model.
From RocqSAT Require Import State.
From RocqSAT Require Import WellFormed.
From RocqSAT Require Import Entails.
From RocqSAT Require Import Rule.

(* Restart: forget the whole assignment and keep the formula (Nieuwenhuis et al., Definition 2.14, p. 952). *)
Inductive RestartStep: relation State :=
| r_restart (m: PA) (f: CNF):
  RestartStep (state m f) (state ⟨⟩ f).

(* Restart keeps the formula (Nieuwenhuis et al., p. 952: Lemma 2.7 still holds with Restart). *)
Lemma restart_same_formula: PreservesFormula RestartStep.
Proof. intros m m' f f' Hstep. now inversion Hstep. Qed.

(* Hence it keeps the formula equivalent. *)
Lemma restart_equivalence: PreservesEquivalence RestartStep.
Proof. apply preserves_formula_equivalence, restart_same_formula. Qed.

(* The empty assignment is well-formed. *)
Lemma restart_well_formed: PreservesWellFormed RestartStep.
Proof. intros m m' f f' Hstep _. inversion Hstep; subst. apply initial_well_formed. Qed.

(* The empty assignment is entailed by every formula. *)
Lemma restart_entails: PreservesEntails RestartStep.
Proof. intros m m' f f' Hstep _. inversion Hstep; subst. apply e_nil. Qed.

(* Restart never leads to fail. *)
Lemma restart_never_fails: forall (s: State), ~ RestartStep s fail.
Proof. intros s Hstep. inversion Hstep. Qed.

(* Restart is not a Rule in the sense of Rule.v: it can make the measure larger, and it can also
   fire in a model of the formula. That is why Restart is added next to the rules, in TransExt.v. *)
