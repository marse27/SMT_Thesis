From Stdlib Require Import List.
From Stdlib Require Import Arith.
From Stdlib Require Import Relations.

From RocqSAT Require Import Atom.
From RocqSAT Require Import Lit.
From RocqSAT Require Import Clause.
From RocqSAT Require Import CNF.
From RocqSAT Require Import Assignment.
From RocqSAT Require Import Evaluation.
From RocqSAT Require Import Model.
From RocqSAT Require Import State.
From RocqSAT Require Import WellFormed.
From RocqSAT Require Import Entails.
From RocqSAT Require Import Measure.
From RocqSAT Require Import Rule.

(* Learn: add a clause c that follows from the formula, if each atom of c occurs in the formula or in
   the assignment (Nieuwenhuis et al., Definition 2.5, p. 945). "The atom of l occurs in f" is written as
   "l or ¬l occurs in f", as in Dijkstra's Backjump and Bounded. *)
Inductive LearnStep: relation State :=
| r_learn (m: PA) (f: CNF) (c: Clause):
  (forall (l: Lit), l ∈ c -> (l ∈ f \/ ¬l ∈ f) \/ (l ∈ m \/ ¬l ∈ m)) ->
  f ⊨ CNF.singleton c ->
  LearnStep (state m f) (state m (CNF.add c f)).

(* ---- Helper lemmas about adding a clause to a formula ---- *)

(* Clauses that are equal as sets have the same value. *)
Lemma c_eval_equal: forall (m: PA) (c c': Clause), Clause.Equal c c' -> c_eval m c = c_eval m c'.
Proof.
  intros m c c' Heq. unfold c_eval.
  now rewrite (Clause.c_equal_exists _ c c' Heq), (Clause.c_equal_forall _ c c' Heq).
Qed.

(* A model of f with c added is a model of f that makes c true. *)
Lemma model_add_iff: forall (m: PA) (f: CNF) (c: Clause),
  Model m (CNF.add c f) <-> c_eval m c = Some true /\ Model m f.
Proof.
  intros m f c. unfold Model. rewrite !f_eval_true_iff. split.
  - intros H. split.
    + apply H. apply CNF.add_spec. now left.
    + intros c' Hc'. apply H. apply CNF.add_spec. now right.
  - intros [Hc Hf] c' Hc'. apply CNF.add_spec in Hc' as [Heq|Hc'].
    + now rewrite (c_eval_equal m c' c Heq).
    + now apply Hf.
Qed.

(* Adding a clause that follows from f gives an equivalent formula
   (Nieuwenhuis et al., Lemma 2.7(3), p. 947). *)
Lemma equivalent_add: forall (f: CNF) (c: Clause),
  f ⊨ CNF.singleton c -> Equivalent f (CNF.add c f).
Proof.
  intros f c Hc. split.
  - intros m Hm. apply model_add_iff. split.
    + apply model_singleton_iff. now apply Hc.
    + assumption.
  - intros m Hm. now apply model_add_iff in Hm as [_ Hm].
Qed.

(* A literal of f with c added is a literal of c or of f. *)
Lemma in_add_lit: forall (f: CNF) (c: Clause) (l: Lit), l ∈ CNF.add c f -> l ∈ c \/ l ∈ f.
Proof.
  intros f c l [c' [Hl Hc']]. apply CNF.add_spec in Hc' as [Heq|Hc'].
  - left. now apply (Heq l).
  - right. now exists c'.
Qed.

(* A literal of f is still a literal of f with c added. *)
Lemma in_add_lit_r: forall (f: CNF) (c: Clause) (l: Lit), l ∈ f -> l ∈ CNF.add c f.
Proof.
  intros f c l [c' [Hl Hc']]. exists c'. split.
  - assumption.
  - apply CNF.add_spec. now right.
Qed.

(* A literal and its negation have the same atom. *)
Lemma extract_neg: forall (l: Lit), extract (¬l) = extract l.
Proof. intros l. apply Neg.extract_eq. right. reflexivity. Qed.

(* If every atom of f is at most k, then so is the largest one. *)
Lemma max_atom_f_bound: forall (f: CNF) (k: nat),
  (forall (l: Lit), l ∈ f -> extract l <= k) -> max_atom_f f <= k.
Proof.
  intros f k H. unfold max_atom_f. apply list_max_le. apply Forall_forall. intros x Hx.
  apply in_map_iff in Hx as [l [<- Hl]]. apply in_flat_map in Hl as [c [Hc Hl]].
  apply H. exists c. split.
  - apply Clause.elements_spec1. apply SetoidList.InA_alt. now exists l.
  - apply CNF.elements_spec1. apply SetoidList.InA_alt. exists c. split.
    + reflexivity.
    + assumption.
Qed.

(* Adding a clause whose atoms all occur in f does not change the largest atom of f. *)
Lemma max_atom_f_add: forall (f: CNF) (c: Clause),
  (forall (l: Lit), l ∈ c -> l ∈ f \/ ¬l ∈ f) -> max_atom_f (CNF.add c f) = max_atom_f f.
Proof.
  intros f c Hc. apply Nat.le_antisymm.
  - apply max_atom_f_bound. intros l Hl. apply in_add_lit in Hl as [Hl|Hl].
    + destruct (Hc l Hl) as [Hf|Hf].
      * now apply (max_atom_f_le f l).
      * rewrite <- extract_neg. now apply (max_atom_f_le f (¬l)).
    + now apply (max_atom_f_le f l).
  - apply max_atom_f_bound. intros l Hl. apply (max_atom_f_le (CNF.add c f) l).
    + now apply in_add_lit_r.
    + reflexivity.
Qed.

(* ---- The properties of Learn ---- *)

(* Learn keeps the formula equivalent (Nieuwenhuis et al., Lemma 2.7(3), p. 947). *)
Lemma learn_equivalence: PreservesEquivalence LearnStep.
Proof.
  intros m m' f f' Hstep. inversion Hstep as [? ? c Hatoms Hc]; subst. now apply equivalent_add.
Qed.

(* Learn keeps states well-formed: the assignment does not change and the formula only grows
   (Nieuwenhuis et al., Lemma 2.7(1-2), p. 947). *)
Lemma learn_well_formed: PreservesWellFormed LearnStep.
Proof.
  intros m m' f f' Hstep [Hnodup Hbounded]. inversion Hstep as [? ? c Hatoms Hc]; subst. split.
  - assumption.
  - intros l Hl. destruct (Hbounded l Hl) as [Hf|Hf].
    + left. now apply in_add_lit_r.
    + right. now apply in_add_lit_r.
Qed.

(* Learn keeps the assignment entailed, by the new, equivalent formula
   (Nieuwenhuis et al., Lemma 2.7(4), p. 948). *)
Lemma learn_entails: PreservesEntails LearnStep.
Proof.
  intros m m' f f' Hstep Hentails. pose proof (learn_equivalence m m' f f' Hstep) as Heqv.
  inversion Hstep; subst. now apply (entails_equivalent f).
Qed.

(* Learn does not change the assignment (used in Nieuwenhuis et al., proof of Theorem 2.11, p. 950). *)
Lemma learn_keeps_trail: forall (m m': PA) (f f': CNF), LearnStep (state m f) (state m' f') -> m' = m.
Proof. intros m m' f f' Hstep. now inversion Hstep. Qed.

(* Learn never leads to fail. *)
Lemma learn_never_fails: forall (s: State), ~ LearnStep s fail.
Proof. intros s Hstep. inversion Hstep. Qed.

(* From a well-formed state, every atom of the learned clause already occurs in f, so Learn does not
   change the largest atom of the formula. *)
Lemma learn_max_atom: forall (m m': PA) (f f': CNF),
  WellFormed (state m f) -> LearnStep (state m f) (state m' f') -> max_atom_f f' = max_atom_f f.
Proof.
  intros m m' f f' [_ Hbounded] Hstep. inversion Hstep as [? ? c Hatoms Hc]; subst.
  apply max_atom_f_add. intros l Hl. destruct (Hatoms l Hl) as [Hf|[Hm|Hm]].
  - assumption.
  - now apply Hbounded.
  - apply Hbounded in Hm as [Hf|Hf].
    + now right.
    + left. now rewrite Neg.involutive in Hf.
Qed.
