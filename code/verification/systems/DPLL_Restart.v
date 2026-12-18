From Stdlib Require Import List.
From Stdlib Require Import Basics.
From Stdlib Require Import Relations.
Import ListNotations.

From RocqSAT Require Import CNF.
From RocqSAT Require Import Assignment.
From RocqSAT Require Import Model.
From RocqSAT Require Import State.
From RocqSAT Require Import WellFormed.
From RocqSAT Require Import Rule.
From RocqSAT Require Import Trans.
From RocqSAT Require Import Satisfiability.
From RocqSAT Require Import TransExt.
From RocqSAT Require Import RestartTermination.
From RocqSAT.rules Require Import Fail.
From RocqSAT.systems Require DPLL_BJ.
From RocqSAT.systems Require DPLL_BL.

(* The final results for Dijkstra's DPLL_BJ and for DPLL_BL (DPLL_BJ with Learn+Backjump), with Learn and
   Restart. Nieuwenhuis et al. (p. 952): "all results of this section hold as long as one can
   ensure that a final state with respect to Basic DPLL is eventually reached". *)

(* ---- Correctness: Nieuwenhuis et al., Theorem 2.12 (p. 951), with Learn and Restart ---- *)

(* Any run of DPLL_BJ with Learn and Restart steps in between that ends in a final state answers
   correctly: fail exactly when f is unsatisfiable, and otherwise a model of f. *)
Corollary final_learn_restart: forall (f: CNF) (s: State),
  state ⟨⟩ f ~~>*[DPLL_BJ] s -> Final DPLL_BJ s ->
  (s = fail <-> Unsat f) /\ (forall (m: PA) (f': CNF), s = state m f' -> Model m f).
Proof.
  intros f s. apply final_ext.
  - apply DPLL_BJ.dpll_bj_fail_only.
  - apply DPLL_BJ.final_model.
Qed.

(* The same for DPLL_BL. *)
Corollary final_learn_restart_bl: forall (f: CNF) (s: State),
  state ⟨⟩ f ~~>*[DPLL_BL.DPLL_BL] s -> Final DPLL_BL.DPLL_BL s ->
  (s = fail <-> Unsat f) /\ (forall (m: PA) (f': CNF), s = state m f' -> Model m f).
Proof.
  intros f s. apply final_ext.
  - apply DPLL_BL.dpll_bl_fail_only.
  - apply DPLL_BL.final_model.
Qed.

(* ---- Termination with at most N restarts ---- *)

(* DPLL_BJ with at most N restarts has no infinite runs. *)
Theorem restart_terminates: forall (N: nat), well_founded (flip (RestartTrans DPLL_BJ N)).
Proof.
  intros N. apply restart_well_founded.
Qed.

(* The same for DPLL_BL: learning with every backjump, and at most N restarts. *)
Theorem learn_restart_terminates: forall (N: nat), well_founded (flip (RestartTrans DPLL_BL.DPLL_BL N)).
Proof.
  intros N. apply restart_well_founded.
Qed.

(* ---- Total correctness ---- *)

(* A run on pairs from the initial state that cannot continue ends in a final state that answers
   the satisfiability of f, for any rules rs with the properties of Dijkstra's main theorems. *)
Lemma restart_correct_general: forall (rs: list Rule) (N: nat) (f: CNF) (s: State) (k: nat),
  (forall (r: Rule) (s: State), In r rs -> step r s fail -> FailStep s fail) ->
  (forall (m: PA) (f: CNF), WellFormed (state m f) -> Entails.Entails f m -> Final rs (state m f) -> Model m f) ->
  clos_refl_trans _ (RestartTrans rs N) (state ⟨⟩ f, 0) (s, k) ->
  (~ exists (x: State * nat), RestartTrans rs N (s, k) x) ->
  (s = fail <-> Unsat f) /\ (forall (m: PA) (f': CNF), s = state m f' -> Model m f).
Proof.
  intros rs N f s k Hfail Hmodel Hrun Hstuck.
  pose proof (restart_derivation_ext rs N _ _ _ _ Hrun) as Hderivation.
  apply (final_ext rs).
  - assumption.
  - assumption.
  - assumption.
  - apply (restart_final rs N s k).
    + destruct s as [|m f'].
      * exact I.
      * apply (derivation_ext_well_formed rs ⟨⟩ m f f' Hderivation). apply initial_well_formed.
    + assumption.
Qed.

(* Total correctness of DPLL_BJ with at most N restarts: every run stops (restart_terminates), and
   where it stops, the answer is right. *)
Theorem restart_correct: forall (N: nat) (f: CNF) (s: State) (k: nat),
  clos_refl_trans _ (RestartTrans DPLL_BJ N) (state ⟨⟩ f, 0) (s, k) ->
  (~ exists (x: State * nat), RestartTrans DPLL_BJ N (s, k) x) ->
  (s = fail <-> Unsat f) /\ (forall (m: PA) (f': CNF), s = state m f' -> Model m f).
Proof.
  intros N f s k. apply restart_correct_general.
  - apply DPLL_BJ.dpll_bj_fail_only.
  - apply DPLL_BJ.final_model.
Qed.

(* The same for DPLL_BL with at most N restarts. *)
Theorem learn_restart_correct: forall (N: nat) (f: CNF) (s: State) (k: nat),
  clos_refl_trans _ (RestartTrans DPLL_BL.DPLL_BL N) (state ⟨⟩ f, 0) (s, k) ->
  (~ exists (x: State * nat), RestartTrans DPLL_BL.DPLL_BL N (s, k) x) ->
  (s = fail <-> Unsat f) /\ (forall (m: PA) (f': CNF), s = state m f' -> Model m f).
Proof.
  intros N f s k. apply restart_correct_general.
  - apply DPLL_BL.dpll_bl_fail_only.
  - apply DPLL_BL.final_model.
Qed.
