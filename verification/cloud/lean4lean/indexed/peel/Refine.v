(** The new reader preserves every previously conclusive answer.
    Stripping may extend a finite trace or even make it infinite.
    In particular, a spent round budget must remain spent. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy.
From Joint Require Import BottomView.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadDecision HeadPump.
From Bridge Require Observe Chronology.
From Live Require Suspend Probe Twins.
From Peel Require Strip Lookup.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition classify env w := Probe.classify (Strip.erase env) w.
Definition run env w := Probe.run (Strip.erase env) w.

Theorem fast env w : Chronology.ordered env -> run env w=classify env w.
Proof. intro ord. apply Probe.fast. now apply Lookup.chronological. Qed.

Lemma carry env w ds r : path env w ds r -> path (Strip.erase env) w ds r.
Proof.
  induction 1 as [w|n t u ds r get sub ih];[constructor|].
  eapply move;[exact (proj1 (@Lookup.keep env n u get))|exact ih].
Qed.

Theorem extend env w ds r : decide env w=Some (ds,r) ->
  decide (Strip.erase env) w=
  option_map (fun q=>(ds++fst q,snd q)) (decide (Strip.erase env) r).
Proof.
  rewrite HeadDecision.finite_iff. intros [route _]. apply carry in route.
  destruct (decide (Strip.erase env) r) as [[es v]|] eqn:next.
  - apply HeadDecision.finite_iff in next as [sub done].
    apply HeadDecision.finite_iff. split;[exact (HeadPump.chain route sub)|exact done].
  - apply (proj1 (HeadDecision.exact _ _ None)) in next.
    apply (proj2 (HeadDecision.exact _ _ None)). exact (HeadPump.before route next).
Qed.

Lemma spent env k w ds : scan env k w=Some (ds,Spent) ->
  scan (Strip.erase env) k w=Some (ds,Spent).
Proof.
  induction k as [|k ih] in w,ds|-*;[trivial|].
  destruct w as [|n t];[discriminate|]. cbn [scan].
  destruct (read env n) as [[| |u]|] eqn:get;try discriminate.
  rewrite (proj1 (@Lookup.keep env n u get)).
  destruct (scan env k (u++t)) as [[es z]|] eqn:sub;[|discriminate].
  intro h. injection h as <- ->. now rewrite (ih _ _ sub).
Qed.

Theorem loop env w : decide env w=None -> decide (Strip.erase env) w=None.
Proof.
  rewrite !HeadDecision.infinite_iff. intros many k.
  destruct (many k) as [ds hit]. exists ds. now apply spent.
Qed.

Lemma finish env r beta o : final env r -> Probe.inspect env r true beta=Some o ->
  final (Strip.erase env) r /\ Probe.inspect (Strip.erase env) r true beta=Some o.
Proof.
  destruct r as [|n t];[auto|]. unfold Probe.inspect,Observe.inspect,Probe.extra.
  cbn [final]. destruct (read env n) as [[| |u]|] eqn:get.
  - rewrite (proj2 (@Lookup.absent env n) (@HeadStep.absent env n get)). auto.
  - rewrite (proj2 (@Lookup.terminal env n) get). auto.
  - contradiction.
  - destruct (Suspend.peek env n) as [y|] eqn:peek;[|discriminate].
    pose proof (proj1 (@Lookup.keep_frozen env n y peek)) as known.
    rewrite (proj1 (@Suspend.expose _ _ _ known)),known. auto.
Qed.

Theorem conservative env w o : Probe.classify env w=Some o -> classify env w=Some o.
Proof.
  unfold classify,Probe.classify. destruct (decide env w) as [[ds r]|] eqn:hit.
  - destruct (Nat.ltb_spec (length ds) normal_whnf_rounds) as [small|over].
    + apply HeadDecision.finite_iff in hit as [route done]. intro old.
      destruct (@finish env r _ _ done old) as [last same].
      now rewrite (proj2 (@HeadDecision.finite_iff _ _ _ _) (conj (carry route) last)),
        (proj2 (Nat.ltb_lt _ _) small).
    + rewrite (@extend env w ds r hit).
      destruct (decide (Strip.erase env) r) as [[es v]|];[|trivial].
      cbn [option_map fst snd]. rewrite length_app.
      now rewrite (proj2 (Nat.ltb_ge (length ds + length es) normal_whnf_rounds) ltac:(lia)).
  - now rewrite (@loop env w hit).
Qed.

Corollary conservative_run env w o : Chronology.ordered env ->
  Probe.run env w=Some o -> run env w=Some o.
Proof.
  intro ord. rewrite Probe.fast,fast by exact ord. now apply conservative.
Qed.

Definition suspended := ELam NameAnon BDefault (paint Twins.a) (EApp (EBVar 1) (EBVar 0)).
Example twins :
  Probe.run (Twins.env Twins.plain) [Twins.c]=None /\
  Probe.run (Twins.env Twins.eta) [Twins.c]=None /\
  run (Twins.env Twins.plain) [Twins.c]=Some (Probe.Known Observe.Pass) /\
  run (Twins.env Twins.eta) [Twins.c]=Some (Probe.Pause true suspended []).
Proof. vm_compute. repeat split. Qed.

Print Assumptions fast.
Print Assumptions carry.
Print Assumptions extend.
Print Assumptions spent.
Print Assumptions loop.
Print Assumptions finish.
Print Assumptions conservative.
Print Assumptions conservative_run.
Print Assumptions twins.
