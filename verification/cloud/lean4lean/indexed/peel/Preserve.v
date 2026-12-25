(** Admission and checking apply exclusively to the source tables.
    The erased trace uses only names already present in the original
    query or declared among the dependencies of those names. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker Declarations.
From Front Require Import HeadScan HeadDecide.
From Bridge Require Chronology Admitted RankPaths.
From Live Require Suspend Probe.
From Peel Require Strip Lookup Refine Charge.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma present env n :
  Chronology.present (Strip.erase env) n <-> Chronology.present env n.
Proof.
  unfold Chronology.present. rewrite Lookup.lookup.
  destruct (find_decl n env);cbn;split;congruence.
Qed.

Lemma keep env h more out : check_declarations h env more=Accept out ->
  forall n d,find_decl n (Strip.erase env)=Some d -> find_decl n (Strip.erase out)=Some d.
Proof.
  intros ok n d. rewrite !Lookup.lookup.
  destruct (find_decl n env) as [v|] eqn:get;[|discriminate].
  now rewrite (proj1 (@Chronology.earlier h env more out ok n v get)).
Qed.

Lemma costs env out ds :
  (forall n,In n ds -> Strip.depth env n=Strip.depth out n) ->
  Charge.high env ds=Charge.high out ds /\
  Charge.prior env ds=Charge.prior out ds /\
  Charge.final_depth env ds=Charge.final_depth out ds.
Proof.
  induction ds as [|n ds ih];intro eq;[now repeat split|].
  destruct (ih (fun j m=>eq j (or_intror m))) as [a [b c]].
  pose proof (eq n (or_introl eq_refl)) as top.
  split;[cbn [Charge.high];now rewrite top,a|].
  destruct ds as [|j ds].
  - split;[reflexivity|exact top].
  - now rewrite !Charge.shorter,!Charge.final_more,top,b,c.
Qed.

Theorem known env w h more out :
  Chronology.ordered env -> (forall n,In n w -> Chronology.present env n) ->
  check_declarations h env more=Accept out ->
  exists ds r,decide (Strip.erase env) w=Some (ds,r) /\
    decide (Strip.erase out) w=Some (ds,r) /\
    Charge.high env ds=Charge.high out ds /\
    Charge.prior env ds=Charge.prior out ds /\
    Charge.final_depth env ds=Charge.final_depth out ds /\
    (forall n,In n (ds++r) ->
      Strip.depth env n=Strip.depth out n /\
      read (Strip.erase env) n=read (Strip.erase out) n /\
      Suspend.peek (Strip.erase env) n=Suspend.peek (Strip.erase out) n /\
      find_decl n env=find_decl n out).
Proof.
  intros ord all ok.
  pose proof (Lookup.chronological ord) as order.
  assert (seen:forall n,In n w -> Chronology.present (Strip.erase env) n).
  { intros n hit. apply present. now apply all. }
  destruct (@Admitted.known (Strip.erase env) w order seen)
    as (ds & r & hit & _ & found & _).
  assert (same:forall n,In n (ds++r) -> find_decl n env=find_decl n out).
  { intros n mem. pose proof (proj1 (@present env n) (found n mem)) as yes.
    unfold Chronology.present in yes. destruct (find_decl n env) as [d|] eqn:get;
      [symmetry;exact (proj1 (@Chronology.earlier h env more out ok n d get))|congruence]. }
  assert (fee:forall n,In n ds -> Strip.depth env n=Strip.depth out n).
  { intros n mem. unfold Strip.depth. rewrite same;[reflexivity|apply in_or_app;now left]. }
  destruct (@costs env out ds fee) as [a [b c]].
  exists ds,r. split;[exact hit|]. split.
  - exact (@RankPaths.preserve _ _ _ _ (Admitted.closure order) hit seen _
      (@keep env h more out ok)).
  - split;[assumption|]. split;[assumption|]. split;[assumption|].
    intros n mem. unfold Strip.depth,read,Suspend.peek.
    rewrite !Lookup.lookup,(same n mem). now repeat split.
Qed.

Theorem checked f rs env w k ps g x ty h more out :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt ->
  check_declarations h env more=Accept out ->
  exists ds r,decide (Strip.erase env) w=Some (ds,r) /\
    decide (Strip.erase out) w=Some (ds,r) /\
    Charge.high env ds=Charge.high out ds /\
    Charge.prior env ds=Charge.prior out ds /\
    Charge.final_depth env ds=Charge.final_depth out ds /\
    (forall n,In n (ds++r) ->
      Strip.depth env n=Strip.depth out n /\
      read (Strip.erase env) n=read (Strip.erase out) n /\
      Suspend.peek (Strip.erase env) n=Suspend.peek (Strip.erase out) n /\
      find_decl n env=find_decl n out).
Proof.
  intros batch query. apply (@known env w h more out (@Chronology.chronological f rs env batch)).
  exact (@Chronology.references _ w x (@Chronology.checked k env ps g _ ty tt query)).
Qed.

Theorem run f rs env w k ps g x ty h more out :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt ->
  check_declarations h env more=Accept out ->
  Refine.run env w=Refine.run out w.
Proof.
  intros batch query ok.
  pose proof (@Chronology.chronological f rs env batch) as ord.
  rewrite (@Refine.fast env w ord),(@Refine.fast out w (@Chronology.extend h env more out ok ord)).
  destruct (@checked f rs env w k ps g x ty h more out batch query ok)
    as (ds & r & old & new & _ & _ & _ & same).
  unfold Refine.classify,Probe.classify. rewrite old,new.
  destruct r as [|n t];[reflexivity|].
  destruct (same n ltac:(apply in_or_app;right;now left)) as (_ & rd & pk & _).
  unfold Probe.inspect,Observe.inspect,Probe.extra. now rewrite rd,pk.
Qed.

Print Assumptions present.
Print Assumptions keep.
Print Assumptions costs.
Print Assumptions known.
Print Assumptions checked.
Print Assumptions run.
