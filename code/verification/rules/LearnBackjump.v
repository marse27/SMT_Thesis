From Stdlib Require Import Relations.

From Equations Require Import Equations.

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
From RocqSAT.rules Require Import Backjump.
From RocqSAT.rules Require Import Learn.

(* Backjump and learn the backjump clause c' in one step. Nieuwenhuis et al. (p. 950): "Learn is typically only
   applied together with Backjump in order to learn the corresponding backjump clause". Blanchette et al.
   (Section 3.4, p. 345) define this rule, Learn+Backjump. The side conditions are exactly those of
   Dijkstra's Backjump (rules/Backjump.v); the only difference is that c' is added to the formula. *)
Inductive LearnBackjumpStep: relation State :=
| r_learn_backjump (m n: PA) (f: CNF) (c c': Clause) (l l': Lit):
  c ∈ f ->
  c_eval ⟨m; l ++ n⟩ c = Some false ->
  f ⊨ CNF.singleton c' ->
  l' ∈ c' ->
  c_eval m (Clause.remove l' c') = Some false ->
  Undef m l' ->
  l' ∈ f \/ ¬l' ∈ f ->
  LearnBackjumpStep (state ⟨m; l ++ n⟩ f) (state ⟨m, l'⟩ (CNF.add c' f)).

(* A Learn+Backjump step is a Backjump step followed by a Learn step
   (Blanchette et al., Section 3.4, p. 345). *)
Lemma learn_backjump_split: forall (m m': PA) (f f': CNF),
  LearnBackjumpStep (state m f) (state m' f') ->
  BackjumpStep (state m f) (state m' f) /\ LearnStep (state m' f) (state m' f').
Proof.
  intros m m' f f' Hstep.
  inversion Hstep as [m0 n0 ? c c' l l' Hc_in_f Hconflict Hentailed Hl_in_c Hrest Hundef Hl_in_f]; subst.
  split.
  - now apply (r_backjump m0 n0 f c c' l l').
  - apply r_learn.
    + (* l' occurs in f; every other literal k of c' is false in m0, so ¬k is in the assignment. *)
      intros k Hk. destruct (Lit.eq_dec k l') as [->|Hneq].
      * now left.
      * right. right. right. apply l_eval_false_in. rewrite c_eval_false_iff in Hrest. apply Hrest.
        apply Clause.remove_spec. split.
        -- assumption.
        -- assumption.
    + assumption.
Qed.

(* Dijkstra's measure of a state only depends on the assignment and on the largest atom of the formula.
   So a decrease stays a decrease if the formula is replaced by one with the same largest atom. *)
Lemma state_lt_formula: forall (g: CNF) (s: State) (m: PA) (f f': CNF),
  max_atom_f f' = max_atom_f f -> s >>[g] state m f -> s >>[g] state m f'.
Proof.
  intros g s m f f' Hmax H. unfold StateLt, MR in *. simp state_measure in *.
  unfold score, score_total in *. now rewrite Hmax.
Qed.

(* From a well-formed state, Learn+Backjump keeps the largest atom of the formula. *)
Lemma learn_backjump_max_atom: forall (m m': PA) (f f': CNF),
  WellFormed (state m f) -> LearnBackjumpStep (state m f) (state m' f') -> max_atom_f f' = max_atom_f f.
Proof.
  intros m m' f f' Hwf Hstep. apply learn_backjump_split in Hstep as [Hbj Hlearn].
  apply (learn_max_atom m' m' f f').
  - now apply (backjump_well_formed m m' f f Hbj).
  - assumption.
Qed.

Lemma learn_backjump_equivalence: PreservesEquivalence LearnBackjumpStep.
Proof.
  intros m m' f f' Hstep. apply learn_backjump_split in Hstep as [_ Hlearn].
  now apply learn_equivalence in Hlearn.
Qed.

Lemma learn_backjump_well_formed: PreservesWellFormed LearnBackjumpStep.
Proof.
  intros m m' f f' Hstep Hwf. apply learn_backjump_split in Hstep as [Hbj Hlearn].
  apply (learn_well_formed m' m' f f' Hlearn). now apply (backjump_well_formed m m' f f Hbj).
Qed.

Lemma learn_backjump_entails: PreservesEntails LearnBackjumpStep.
Proof.
  intros m m' f f' Hstep Hentails. apply learn_backjump_split in Hstep as [Hbj Hlearn].
  apply (learn_entails m' m' f f' Hlearn). now apply (backjump_entails m m' f f Hbj).
Qed.

(* Unlike Learn, Learn+Backjump lowers the measure: it backjumps, and learning does not change the
   largest atom. *)
Lemma learn_backjump_state_lt: Decreasing LearnBackjumpStep.
Proof.
  intros m f s' Hwf Hstep. destruct s' as [|m' f'].
  - inversion Hstep.
  - pose proof (learn_backjump_max_atom m m' f f' Hwf Hstep) as Hmax.
    apply learn_backjump_split in Hstep as [Hbj _].
    apply (state_lt_formula f (state m f) m' f f' Hmax). now apply (backjump_state_lt m f (state m' f) Hwf Hbj).
Qed.

Lemma learn_backjump_model_final: ModelFinal LearnBackjumpStep.
Proof.
  intros m f Hmodel Hdef [s Hstep]. destruct s as [|m' f'].
  - inversion Hstep.
  - apply learn_backjump_split in Hstep as [Hbj _].
    apply (backjump_model_final m f Hmodel Hdef). now exists (state m' f).
Qed.

(* Learn+Backjump as a rule of Dijkstra's transition system (Rule.v). *)
Definition LearnBackjump: Rule := {|
  step := LearnBackjumpStep;
  rule_equivalence := learn_backjump_equivalence;
  rule_well_formed := learn_backjump_well_formed;
  rule_entails := learn_backjump_entails;
  rule_decreasing := learn_backjump_state_lt;
  rule_model_final := learn_backjump_model_final
|}.
