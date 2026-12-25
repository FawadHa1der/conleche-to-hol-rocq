(** The same closed, checked identity query, the same public type,
    the same entire forwarding summary and opposite answers to the
    reflection question for raw replacements of its argument. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy SemanticModel.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader
  ArrowMachine BottomView BottomSelf PrefixMatchAlias SeedTower ComposeData.
From Joint Require Reduction Scott BottomRawInfer.
From Front Require Import HeadScan HeadStep HeadDecide.
From Front Require HeadExact.
From Bridge Require Observe Fast CostTable.
From Live Require Metadata Probe Suspend.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition z:=index 110.
Definition c:=index 111.
Definition a:=leaf 0.
Definition b:=D a.
Definition ty:=paint (D b).
Definition lam u:=ELam NameAnon BDefault (paint b) u.
Definition plain:=lam (EMData (EBVar 0)).
Definition eta:=lam (EMData (ELam NameAnon BDefault (paint a) (EApp (EBVar 1) (EBVar 0)))).
Definition link:=lam (call z (EBVar 0)).
Definition env v:=[entry exposed c [] ty link;entry exposed z [] ty v].
Definition batch v:=[submit exposed z [] ty v;submit exposed c [] ty link].
Definition accepted v:=
  check_declarations 7 [] (batch v)=Accept (env v) /\
  check 7 (env v) [] empty_context (call c (body (ident a))) (paint b)=Accept tt.
Example both : accepted plain /\ accepted eta.
Proof. vm_compute. repeat split. Qed.

Example same :
  CostTable.table (env plain)=CostTable.table (env eta) /\
  decide (env plain) [c]=Some ([c],[z]) /\ decide (env eta) [c]=Some ([c],[z]) /\
  Probe.run (env plain) [c]=None /\ Probe.run (env eta) [c]=None /\
  defeq 12 [] [] empty_context plain eta=Accept true /\
  check_defeq 12 [] [] empty_context plain eta=Accept tt.
Proof. vm_compute. repeat split. Qed.

Lemma instructions n :
  read (env plain) n=read (env eta) n /\
  Suspend.peek (env plain) n=Suspend.peek (env eta) n.
Proof.
  unfold read,Suspend.peek,env. cbn [find_decl entry exposed decl_name].
  destruct (name_eqb n c),(name_eqb n z);split;reflexivity.
Qed.

Theorem indistinguishable w :
  Fast.run (env plain) w=Fast.run (env eta) w /\
  Probe.run (env plain) w=Probe.run (env eta) w.
Proof.
  unfold Fast.run,Probe.run. rewrite (proj1 same).
  destruct (CostTable.plan _ _) as [d [|n t]];[now split|].
  unfold Fast.outcome,Probe.inspect,Observe.inspect,Probe.extra.
  now rewrite (proj1 (instructions n)),(proj2 (instructions n)).
Qed.

Lemma endpoint : Metadata.endpoint (env plain) z 0.
Proof. exists z,ty,HintOpaque,NameAnon,BDefault,(paint b). reflexivity. Qed.

Theorem strict colour : (forall t,forget (colour t)=t) ->
  Observe.reflects (env plain) [c] colour.
Proof.
  intros erase t sc. assert (pg:program empty_context (body (colour t))).
  { exists 0,BottomWorld.bottom,(colour t). split;[intros i lt;lia|]. split;[|reflexivity].
    apply (proj1 (scoped_label (fun _=>tt) (colour t) 0)).
    change (Arrows.scoped 0 (forget (colour t))). now rewrite erase. }
  unfold Observe.succeeds,body.
  rewrite (@Metadata.halts (env plain) [c] [c] z 0 [] empty_context BottomWorld.bottom
    (colour t) eq_refl endpoint pg (BottomRawInfer.support _ _)),erase.
  split;[tauto|intro h;split;[apply Nat.ltb_lt;reflexivity|exact h]].
Qed.

Theorem lazy colour : ~Observe.reflects (env eta) [c] colour.
Proof.
  intro reflects. apply Scott.omega_never.
  apply (proj1 (reflects Reduction.omega ltac:(cbn;lia))).
  unfold Observe.succeeds. exists 3.
  unfold whnf. rewrite HeadExact.supported,BottomRawInfer.support.
  destruct (colour Reduction.omega);eexists;reflexivity.
Qed.

Theorem obstruction colour : (forall t,forget (colour t)=t) ->
  ~exists test:CostTable.rows->Prop,forall v,accepted v ->
    (test (CostTable.table (env v)) <-> Observe.reflects (env v) [c] colour).
Proof.
  intros erase (test & spec). apply (@lazy colour). apply (spec _ (proj2 both)).
  rewrite <-(proj1 same). apply (spec _ (proj1 both)). now apply strict.
Qed.

(** Even granting the executable equality test and the checked
    identity instance, equality need not preserve this property of
    the raw replacements. No typing claim is made for omega. *)
Theorem counterexample colour : (forall t,forget (colour t)=t) ->
  exists v u,accepted v /\ accepted u /\
    check_defeq 12 [] [] empty_context v u=Accept tt /\
    CostTable.table (env v)=CostTable.table (env u) /\
    (forall w, Probe.run (env v) w=Probe.run (env u) w) /\
    Observe.reflects (env v) [c] colour /\ ~Observe.reflects (env u) [c] colour.
Proof.
  intro erase. exists plain,eta. split;[exact (proj1 both)|]. split;[exact (proj2 both)|].
  split;[destruct same as (_ & _ & _ & _ & _ & _ & eq);exact eq|].
  split;[exact (proj1 same)|]. split;[intro w;exact (proj2 (indistinguishable w))|].
  split;[now apply strict|apply lazy].
Qed.

Print Assumptions both.
Print Assumptions same.
Print Assumptions instructions.
Print Assumptions indistinguishable.
Print Assumptions endpoint.
Print Assumptions strict.
Print Assumptions lazy.
Print Assumptions obstruction.
Print Assumptions counterexample.
