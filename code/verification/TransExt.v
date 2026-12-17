From Stdlib Require Import List.
From Stdlib Require Import Relations.

From RocqSAT Require Import CNF.
From RocqSAT Require Import Assignment.
From RocqSAT Require Import Evaluation.
From RocqSAT Require Import Model.
From RocqSAT Require Import State.
From RocqSAT Require Import WellFormed.
From RocqSAT Require Import Entails.
From RocqSAT Require Import Rule.
From RocqSAT Require Import Trans.
From RocqSAT Require Import Satisfiability.
From RocqSAT.rules Require Import Fail.
From RocqSAT.rules Require Import Learn.
From RocqSAT.rules Require Import Restart.

(* Learn and Restart are not Rules (Rule.v): they do not lower the measure. Nieuwenhuis et al. treat
   them in the same way: final states are "final with respect to Basic DPLL" (p. 947), so Learn and Restart are
   extra steps next to the rules. A step of the extended system is a step of one of the rules rs, a
   Learn step or a Restart step. *)
Inductive TransExt (rs: list Rule): relation State :=
| te_base (s s': State): s ==>[rs] s' -> TransExt rs s s'
| te_learn (s s': State): LearnStep s s' -> TransExt rs s s'
| te_restart (s s': State): RestartStep s s' -> TransExt rs s s'.

(* Zero or more steps of the extended system. *)
Definition DerivationExt (rs: list Rule): relation State := clos_refl_trans State (TransExt rs).

Notation "s ~~>[ rs ] s'" := (TransExt rs s s') (at level 70, format "s  ~~>[ rs ]  s'"): trans_scope.
Notation "s ~~>*[ rs ] s'" := (DerivationExt rs s s') (at level 70, format "s  ~~>*[ rs ]  s'"): trans_scope.

(* ---- Dijkstra's invariants (Nieuwenhuis et al., Lemma 2.7, p. 947) also hold with Learn and Restart ---- *)

(* Every extended step keeps states well-formed. *)
Lemma trans_ext_well_formed: forall (rs: list Rule) (s s': State),
  s ~~>[rs] s' -> WellFormed s -> WellFormed s'.
Proof.
  intros rs s s' Htrans Hwf. destruct Htrans as [s s' Hbase | s s' Hlearn | s s' Hrestart].
  - now apply (trans_well_formed rs s).
  - destruct s as [|m f], s' as [|m' f']; try easy. now apply (learn_well_formed m m' f f').
  - destruct s as [|m f], s' as [|m' f']; try easy. now apply (restart_well_formed m m' f f').
Qed.

(* Every extended step changes the formula only to an equivalent one. *)
Lemma trans_ext_equivalent: forall (rs: list Rule) (m m': PA) (f f': CNF),
  state m f ~~>[rs] state m' f' -> Equivalent f f'.
Proof.
  intros rs m m' f f' Htrans. inversion Htrans as [? ? Hbase | ? ? Hlearn | ? ? Hrestart]; subst.
  - now apply (trans_equivalent rs m m').
  - now apply (learn_equivalence m m').
  - now apply (restart_equivalence m m').
Qed.

(* Every extended step keeps the assignment entailed. *)
Lemma trans_ext_entails: forall (rs: list Rule) (m m': PA) (f f': CNF),
  state m f ~~>[rs] state m' f' -> Entails f m -> Entails f' m'.
Proof.
  intros rs m m' f f' Htrans. inversion Htrans as [? ? Hbase | ? ? Hlearn | ? ? Hrestart]; subst.
  - now apply (trans_entails rs).
  - now apply learn_entails.
  - now apply restart_entails.
Qed.

(* A property that every extended step between states keeps is kept by every extended derivation *)
Lemma derivation_ext_invariant: forall (rs: list Rule) (P: PA -> CNF -> Prop),
  (forall (m m': PA) (f f': CNF), state m f ~~>[rs] state m' f' -> P m f -> P m' f') ->
  forall (m m': PA) (f f': CNF), state m f ~~>*[rs] state m' f' -> P m f -> P m' f'.
Proof.
  intros rs P Hstep m m' f f' H.
  remember (state m f) as s eqn:Hs. remember (state m' f') as s' eqn:Hs'.
  revert m f m' f' Hs Hs'.
  induction H as [x y Htrans | x | x y z H1 IH1 H2 IH2]; intros m f m' f' Hs Hs'; subst.
  - now apply Hstep.
  - injection Hs' as -> ->. auto.
  - destruct y as [|m0 f0].
    + (* No step starts from fail, so a derivation from fail stays at fail. *)
      exfalso. clear IH1 IH2. apply clos_rt_rt1n_iff in H2.
      inversion H2 as [|y' z' Htrans Hrest]; subst.
      inversion Htrans as [? ? Hbase | ? ? Hlearn | ? ? Hrestart]; subst.
      * inversion Hbase.
      * inversion Hlearn.
      * inversion Hrestart.
    + intros HP. apply (IH2 m0 f0 m' f').
      * reflexivity.
      * reflexivity.
      * now apply (IH1 m f m0 f0).
Qed.

Lemma derivation_ext_well_formed: forall (rs: list Rule) (m m': PA) (f f': CNF),
  state m f ~~>*[rs] state m' f' -> WellFormed (state m f) -> WellFormed (state m' f').
Proof.
  intros rs. apply derivation_ext_invariant. intros m m' f f'. apply trans_ext_well_formed.
Qed.

Lemma derivation_ext_equivalent: forall (rs: list Rule) (m m': PA) (f f': CNF),
  state m f ~~>*[rs] state m' f' -> Equivalent f f'.
Proof.
  intros rs m m' f f' H.
  apply (derivation_ext_invariant rs (fun (_: PA) (g: CNF) => Equivalent f g)) with (m := m) (m' := m') (f := f).
  - intros m0 m1 f0 f1 Htrans Hf0. apply trans_ext_equivalent in Htrans. now apply equivalent_trans with f0.
  - assumption.
  - apply equivalent_refl.
Qed.

Lemma derivation_ext_entails: forall (rs: list Rule) (m m': PA) (f f': CNF),
  state m f ~~>*[rs] state m' f' -> Entails f m -> Entails f' m'.
Proof. intros rs. apply derivation_ext_invariant. intros m m' f f'. apply trans_ext_entails. Qed.

(* A run of the rules alone is also a run of the extended system. *)
Lemma derivation_ext_base: forall (rs: list Rule) (s s': State),
  s ==>*[rs] s' -> s ~~>*[rs] s'.
Proof.
  intros rs s s' H. induction H as [x y Htrans | x | x y z _ IH1 _ IH2].
  - apply rt_step. now apply te_base.
  - apply rt_refl.
  - now apply rt_trans with y.
Qed.

(* An extended derivation that ends in fail passes through a state that steps to fail directly, and
   that step is a step of one of the rules (Learn and Restart never lead to fail). *)
Lemma fail_predecessor_ext: forall (rs: list Rule) (m: PA) (f: CNF),
  state m f ~~>*[rs] fail ->
  exists (m': PA) (f': CNF), state m f ~~>*[rs] state m' f' /\ state m' f' ==>[rs] fail.
Proof.
  intros rs m f H. apply clos_rt_rtn1_iff in H.
  remember (state m f) as s eqn:Hs. remember fail as s' eqn:Hs'.
  revert Hs'. induction H as [|y z Htrans H IH]; intros Hs'; subst.
  - discriminate.
  - destruct y as [|m0 f0].
    + now apply IH.
    + exists m0, f0. split.
      * now apply clos_rt_rtn1_iff.
      * inversion Htrans as [? ? Hbase | ? ? Hlearn | ? ? Hrestart]; subst.
        -- assumption.
        -- exfalso. now apply (learn_never_fails (state m0 f0)).
        -- exfalso. now apply (restart_never_fails (state m0 f0)).
Qed.

(* ---- Nieuwenhuis et al., Theorem 2.12 (p. 951), for runs with Learn and Restart ---- *)

(* A Fail step from an entailed state shows that every formula equivalent to its formula is
   unsatisfiable. *)
Lemma fail_step_unsat: forall (f f': CNF) (m: PA),
  Equivalent f f' -> Entails f' m -> FailStep (state m f') fail -> Unsat f.
Proof.
  intros f f' m [Hff' _] Hentails Hstep [m' Hsat].
  inversion Hstep as [? ? c Hc_in_f Hconflict Hno_dec]; subst.
  apply Hff' in Hsat.
  destruct (entails_extend f' ⟨⟩ m m') as [m'' Hm''].
  - now rewrite PA.app_empty_l.
  - assumption.
  - apply model_union_iff. split.
    + assumption.
    + apply model_units_iff. intros l [].
  - apply model_union_iff in Hm'' as [Hf Htrail]. rewrite PA.app_empty_l in Htrail.
    unfold Model in Hf. rewrite f_eval_true_iff in Hf. apply Hf in Hc_in_f.
    apply (units_transfer_c m'' _ _ Htrail) in Hconflict. congruence.
Qed.

(* If only Fail leads to fail, an extended run that reaches fail shows that f is unsatisfiable. *)
Lemma fail_unsat_ext: forall (rs: list Rule) (f: CNF),
  (forall (r: Rule) (s: State), In r rs -> step r s fail -> FailStep s fail) ->
  state ⟨⟩ f ~~>*[rs] fail -> Unsat f.
Proof.
  intros rs f Hfail Hderivation.
  apply fail_predecessor_ext in Hderivation as [m [f' [Hderivation Htrans]]].
  apply trans_rule in Htrans as [r [Hr Hstep]].
  apply (fail_step_unsat f f' m).
  - now apply derivation_ext_equivalent in Hderivation.
  - apply (derivation_ext_entails rs ⟨⟩ m f f' Hderivation). constructor.
  - now apply (Hfail r).
Qed.

(* If final well-formed entailed states are models, then the assignment of a reachable final state is
   a model of the formula we started with (Learn changes the formula, but only to an equivalent one). *)
Lemma final_reachable_model_ext: forall (rs: list Rule) (m: PA) (f f': CNF),
  (forall (m: PA) (f: CNF), WellFormed (state m f) -> Entails f m -> Final rs (state m f) -> Model m f) ->
  state ⟨⟩ f ~~>*[rs] state m f' -> Final rs (state m f') -> Model m f.
Proof.
  intros rs m f f' Hmodel Hderivation Hfinal. pose proof Hderivation as [_ Hf'f]%derivation_ext_equivalent.
  apply Hf'f. apply Hmodel.
  - apply (derivation_ext_well_formed rs ⟨⟩ m f f' Hderivation). apply initial_well_formed.
  - apply (derivation_ext_entails rs ⟨⟩ m f f' Hderivation). constructor.
  - assumption.
Qed.

(* Nieuwenhuis et al., Theorem 2.12 (p. 951): take any run from the initial state of f, with Learn
   and Restart steps in between, that ends in a state s that is final for the rules. Then s is fail
   exactly when f is unsatisfiable, and otherwise the assignment of s is a model of f. *)
Theorem final_ext: forall (rs: list Rule) (f: CNF) (s: State),
  (forall (r: Rule) (s: State), In r rs -> step r s fail -> FailStep s fail) ->
  (forall (m: PA) (f: CNF), WellFormed (state m f) -> Entails f m -> Final rs (state m f) -> Model m f) ->
  state ⟨⟩ f ~~>*[rs] s -> Final rs s ->
  (s = fail <-> Unsat f) /\ (forall (m: PA) (f': CNF), s = state m f' -> Model m f).
Proof.
  intros rs f s Hfail Hmodel Hderivation Hfinal. split.
  - split.
    + intros ->. now apply (fail_unsat_ext rs).
    + intros Hunsat. destruct s as [|m f'].
      * reflexivity.
      * exfalso. apply Hunsat. exists m. now apply (final_reachable_model_ext rs m f f').
  - intros m f' ->. now apply (final_reachable_model_ext rs m f f').
Qed.
