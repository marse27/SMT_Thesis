From Stdlib Require Import List.
From Stdlib Require Import Basics.
Import ListNotations.

From RocqSAT Require Import CNF.
From RocqSAT Require Import Assignment.
From RocqSAT Require Import Model.
From RocqSAT Require Import State.
From RocqSAT Require Import Rule.
From RocqSAT Require Import WellFormed.
From RocqSAT Require Import Entails.
From RocqSAT Require Import Trans.
From RocqSAT Require Import Termination.
From RocqSAT Require Import Strategy.
From RocqSAT Require Import Satisfiability.
From RocqSAT.rules Require Import Fail.
From RocqSAT.rules Require Import Unit.
From RocqSAT.rules Require Import Decide.
From RocqSAT.rules Require Import Backjump.
From RocqSAT.rules Require Import Pure.
From RocqSAT.rules Require Import LearnBackjump.
From RocqSAT.systems Require DPLL_BJ.

(* DPLL_BJ with Learn+Backjump added: a backjump may also learn its backjump clause. Because
   LearnBackjump is a Rule, all of Dijkstra's general theorems (Termination.v, Satisfiability.v) apply
   to this system without any change. *)
Definition DPLL_BL: list Rule := [Fail; Unit; Decide; Backjump; Pure; LearnBackjump].

(* Termination: there are no infinite runs from well-formed states (Nieuwenhuis et al., Theorem 2.11, p. 950,
   for Learn used together with Backjump). *)
Theorem dpll_bl_terminates: well_founded (flip (WellFormedTrans DPLL_BL)).
Proof. apply trans_well_founded. Qed.

(* Only Fail leads to fail. *)
Lemma dpll_bl_fail_only: forall (r: Rule) (s: State), In r DPLL_BL -> step r s fail -> FailStep s fail.
Proof.
  intros r s Hr Hstep. destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
  - assumption.
  - inversion Hstep.
  - inversion Hstep.
  - inversion Hstep.
  - inversion Hstep.
  - inversion Hstep.
Qed.

(* DPLL_BJ is part of DPLL_BL. *)
Lemma dpll_bj_incl: incl DPLL_BJ DPLL_BL.
Proof.
  intros r Hr. destruct Hr as [<-|[<-|[<-|[<-|[<-|[]]]]]].
  - now left.
  - right. now left.
  - right. right. now left.
  - right. right. right. now left.
  - right. right. right. right. now left.
Qed.

(* Final states are the same as for DPLL_BJ: whenever Learn+Backjump applies, Backjump applies too. *)
Lemma final_dpll_bl: forall (s: State), Final DPLL_BL s <-> Final DPLL_BJ s.
Proof.
  intros s. split.
  - intros Hfinal [s' Htrans]. apply Hfinal. exists s'. apply (trans_incl DPLL_BJ).
    + apply dpll_bj_incl.
    + assumption.
  - intros Hfinal [s' Htrans]. inversion Htrans as [r m f s'' Hr Hstep]; subst.
    destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
    + apply Hfinal. exists s'. apply (t_step Fail).
      * now left.
      * assumption.
    + apply Hfinal. exists s'. apply (t_step Unit).
      * right. now left.
      * assumption.
    + apply Hfinal. exists s'. apply (t_step Decide).
      * right. right. now left.
      * assumption.
    + apply Hfinal. exists s'. apply (t_step Backjump).
      * right. right. right. now left.
      * assumption.
    + apply Hfinal. exists s'. apply (t_step Pure).
      * right. right. right. right. now left.
      * assumption.
    + destruct s' as [|m' f'].
      * inversion Hstep.
      * apply learn_backjump_split in Hstep as [Hbj _]. apply Hfinal. exists (state m' f).
        apply (t_step Backjump).
        -- right. right. right. now left.
        -- assumption.
Qed.

(* A final well-formed entailed state is a model of its formula. *)
Theorem final_model: forall (m: PA) (f: CNF),
  WellFormed (state m f) -> Entails f m -> Final DPLL_BL (state m f) -> Model m f.
Proof.
  intros m f Hwf Hentails Hfinal. apply DPLL_BJ.final_model.
  - assumption.
  - assumption.
  - now apply final_dpll_bl.
Qed.

(* From every initial state, a final state is reachable (as in DPLL_BJ.final_exists). *)
Theorem final_exists: forall (f: CNF),
  exists (s: State), state ⟨⟩ f ==>*[DPLL_BL] s /\ Final DPLL_BL s.
Proof.
  intros f. apply final_exists_progress. intros s Hderivation.
  destruct (next_state s) as [s'|] eqn:Hnext.
  - left. exists s'. destruct s as [|m f'].
    + discriminate.
    + apply (trans_incl DPLL_BJ).
      * apply dpll_bj_incl.
      * apply DPLL_BJ.trans_dpll_dpll_bj.
        -- apply (derivation_well_formed DPLL_BL ⟨⟩ m f f' Hderivation). apply initial_well_formed.
        -- apply (derivation_entails DPLL_BL ⟨⟩ m f f' Hderivation). constructor.
        -- now apply next_state_sound.
  - right. apply final_dpll_bl. apply DPLL_BJ.final_basic_dpll_bj.
    destruct next_state_strategy as [_ [Hnone _]]. now apply Hnone.
Qed.

(* Dijkstra's main theorems, now for DPLL_BL. *)
Theorem final_sat_refl: forall (f: CNF),
  (exists (m: PA), state ⟨⟩ f ==>*[DPLL_BL] state m f /\ Final DPLL_BL (state m f)) <-> Sat f.
Proof.
  intros f. apply (sat_iff_final DPLL_BL).
  - right. right. now left.
  - apply final_model.
Qed.

Theorem final_unsat_refl: forall (f: CNF),
  state ⟨⟩ f ==>*[DPLL_BL] fail /\ Final DPLL_BL fail <-> Unsat f.
Proof.
  intros f. apply (unsat_iff_fail DPLL_BL).
  - apply dpll_bl_fail_only.
  - apply final_exists.
  - apply final_model.
Qed.

Theorem sat_decidable: forall (f: CNF), Sat f \/ Unsat f.
Proof.
  intros f. apply (sat_or_unsat DPLL_BL).
  - apply dpll_bl_fail_only.
  - apply final_exists.
  - apply final_model.
Qed.
