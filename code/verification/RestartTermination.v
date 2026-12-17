From Stdlib Require Import Basics.
From Stdlib Require Import Arith.
From Stdlib Require Import Relations.
From Stdlib Require Import Wellfounded.
From Stdlib Require Import Lia.

From RocqSAT Require Import CNF.
From RocqSAT Require Import Assignment.
From RocqSAT Require Import State.
From RocqSAT Require Import WellFormed.
From RocqSAT Require Import Rule.
From RocqSAT Require Import Trans.
From RocqSAT Require Import Termination.
From RocqSAT Require Import TransExt.
From RocqSAT.rules Require Import Restart.

(* Termination with Restart. Nieuwenhuis et al. (Definition 2.15 and Theorem 2.16, p. 952) need
   that a final state "is eventually reached", and ensure this by restarting less and less often.
   We use a simpler condition: at most N restarts. The state is a pair (s, k), with k the number of
   restarts so far, and Restart is only allowed while k < N. *)

(* Steps on pairs (s, k). Rule steps keep k; a Restart needs k < N and adds one to k. *)
Inductive RestartTrans (rs: list Rule) (N: nat): relation (State * nat) :=
| rt_base (s s': State) (k: nat):
  WellFormed s ->
  s ==>[rs] s' ->
  RestartTrans rs N (s, k) (s', k)
| rt_restart (s s': State) (k: nat):
  k < N ->
  RestartStep s s' ->
  RestartTrans rs N (s, k) (s', S k).

(* Termination with at most N restarts: there are no infinite runs on pairs. The proof uses the
   pair (N - k, Dijkstra's measure), compared lexicographically. A Restart lowers N - k; a rule step
   keeps k and lowers Dijkstra's measure (trans_well_founded, Termination.v). *)
Theorem restart_well_founded: forall (rs: list Rule) (N: nat),
  well_founded (flip (RestartTrans rs N)).
Proof.
  intros rs N.
  assert (Hmain: forall (d k: nat), N - k = d -> forall (s: State),
    Acc (flip (RestartTrans rs N)) (s, k)).
  { (* Outer induction: d = N - k, the number of restarts that are still allowed. *)
    intros d. induction d as [d IHd] using (well_founded_induction lt_wf).
    intros k Hd s.
    (* Inner induction: Dijkstra's measure of s. *)
    induction (trans_well_founded rs s) as [s _ IHs].
    constructor. intros [s' k'] Hstep. unfold flip in Hstep.
    inversion Hstep as [s0 s1 k0 Hwf Htrans | s0 s1 k0 Hlt Hrs]; subst.
    - (* A rule step: k stays the same and Dijkstra's measure goes down. *)
      apply IHs. unfold flip, WellFormedTrans. split.
      + assumption.
      + assumption.
    - (* A Restart: one restart less is allowed. *)
      apply (IHd (N - S k)).
      + lia.
      + reflexivity. }
  intros [s k]. now apply (Hmain (N - k) k).
Qed.

(* Every run on pairs is also a run of the extended system of TransExt.v. *)
Lemma restart_derivation_ext: forall (rs: list Rule) (N: nat) (s s': State) (k k': nat),
  clos_refl_trans _ (RestartTrans rs N) (s, k) (s', k') -> s ~~>*[rs] s'.
Proof.
  intros rs N s s' k k' H.
  remember (s, k) as x eqn:Hx. remember (s', k') as y eqn:Hy.
  revert s k s' k' Hx Hy.
  induction H as [x y Hstep | x | x y z _ IH1 _ IH2]; intros s k s' k' Hx Hy; subst.
  - apply rt_step. inversion Hstep as [? ? ? Hwf Htrans | ? ? ? Hlt Hrs]; subst.
    + now apply te_base.
    + now apply te_restart.
  - injection Hy as -> ->. apply rt_refl.
  - destruct y as [s0 k0]. apply rt_trans with s0.
    + now apply (IH1 s k s0 k0).
    + now apply (IH2 s0 k0 s' k').
Qed.

(* A well-formed state without a step on pairs is final for the rules. *)
Lemma restart_final: forall (rs: list Rule) (N: nat) (s: State) (k: nat),
  WellFormed s ->
  (~ exists (x: State * nat), RestartTrans rs N (s, k) x) ->
  Final rs s.
Proof.
  intros rs N s k Hwf Hno [s' Htrans]. apply Hno. exists (s', k). now apply rt_base.
Qed.
