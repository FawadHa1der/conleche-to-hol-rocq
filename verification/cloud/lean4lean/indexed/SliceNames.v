(** Recover a dictionary-independent criterion on actual first-visible
    declarations. Positions are only needed when going back to graphs. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require PickRead AppendPickCore AppendPickBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Fixpoint term (xs:list name) :=
  match xs with
  | []=>EBVar 0
  | n::ys=>EApp (EConst n []) (term ys)
  end.
Definition body_of a xs := ELam NameAnon BDefault (paint a) (term xs).
Definition named a n xs := entry exposed n [] (paint (D a)) (body_of a xs).
Definition input a n xs := submit exposed n [] (paint (D a)) (body_of a xs).
Definition readable p a env := exists gs,PickRead.accept p a env=Some gs.
Definition row a env n p :=
  exists xs,incl xs p /\ find_decl n env=Some (named a n xs).

Lemma translate ns w : term (map (at_name ns) w)=calls ns w (EBVar 0).
Proof. induction w;[reflexivity|]. cbn [calls term map]. now rewrite IHw. Qed.

Lemma translate_back ns xs : incl xs ns ->
  exists w,below (length ns) w /\ map (at_name ns) w=xs.
Proof.
  induction xs as [|x xs ih];intro sub;[exists [];split;constructor|].
  destruct (ih (fun n m=>sub n (or_intror m))) as [w [lt eq]].
  destruct (@PickRead.present ns x (sub x (or_introl eq_refl))) as [i e].
  destruct (PickRead.position e) as [small same].
  exists (i::w). split;[constructor;assumption|]. cbn [map]. congruence.
Qed.

Lemma part ns w : below (length ns) w -> incl (map (at_name ns) w) ns.
Proof.
  intros small n hit. apply in_map_iff in hit as (i & <- & mem).
  apply nth_In. now apply Forall_forall with (x:=i) in small.
Qed.

Lemma snoc p a env n :
  readable (p++[n]) a env <-> readable p a env /\ ~In n p /\ row a env n p.
Proof.
  assert (front:firstn (length p) (p++[n])=p).
  { rewrite firstn_app,firstn_all,Nat.sub_diag. now rewrite app_nil_r. }
  assert (last:at_name (p++[n]) (length p)=n) by (unfold at_name;rewrite app_nth2,Nat.sub_diag by lia;reflexivity).
  assert (same:forall w,below (length p) w -> node (p++[n]) a (length p) w=
    named a n (map (at_name p) w)).
  { intros w bound. unfold node,named,value,body_of. rewrite last,translate.
    pose proof (@AppendPickCore.lift_calls (p++[n]) (length p) w (EBVar 0) bound
      ltac:(rewrite length_app;lia)) as lift. now rewrite front in lift;rewrite lift. }
  unfold readable. split.
  - intros [gs read]. apply PickRead.slice in read as (sep & size & valid0 & seen).
    destruct gs as [|w tail];[rewrite length_app in size;cbn in size;lia|].
    rewrite length_app in size. cbn [length] in size.
    assert (len:length tail=length p) by lia.
    destruct valid0 as [bound good]. destruct seen as [prev hit].
    rewrite len in bound,hit. rewrite same,last in hit by assumption.
    unfold separate in sep. apply NoDup_remove in sep as [apart dis]. rewrite app_nil_r in apart,dis.
    split.
    + exists tail. apply PickRead.slice. split;[assumption|]. split;[exact len|].
      split;[assumption|]. rewrite <-front at 1.
      apply (proj2 (@AppendPickCore.lift_visible (p++[n]) (length p) a env tail good
        ltac:(lia) ltac:(rewrite length_app;lia))). assumption.
    + split;[exact dis|].
      exists (map (at_name p) w). split;[now apply part|assumption].
  - intros [[gs read] [fresh [xs [sub hit]]]].
    apply PickRead.slice in read as (sep & len & good & seen).
    destruct (translate_back sub) as [w [bound eq]].
    exists (w::gs). apply PickRead.slice. split.
    + apply NoDup_app;[assumption|repeat constructor;cbn;tauto|].
      intros x m [<-|[]]. contradiction.
    + split;[rewrite length_app;cbn [length];lia|].
      split;[split;[now rewrite len|assumption]|]. split.
      * apply (proj1 (@AppendPickCore.lift_visible (p++[n]) (length p) a env gs good
          ltac:(lia) ltac:(rewrite length_app;lia))). now rewrite front.
      * rewrite len,same,last,eq by assumption. exact hit.
Qed.

Lemma empty a env : readable [] a env.
Proof. now exists []. Qed.

Lemma unique p a env : readable p a env -> NoDup p.
Proof. intros [gs ok]. now apply PickRead.slice in ok as [nd _]. Qed.

Print Assumptions translate.
Print Assumptions translate_back.
Print Assumptions part.
Print Assumptions snoc.
Print Assumptions empty.
Print Assumptions unique.
