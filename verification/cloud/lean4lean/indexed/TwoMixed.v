(** Keep escape alive on z at price seven. On every query with
    x=y=0 the gate removes the dependence of the reference on the
    signal. On x or y the usual unique-winner edits apply. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import StratClosed SharedLevel MarkerWorld SignalRoute PeakCuts FlatList
  SupportWeight WinnerPeak.
From Joint Require DeepPoint DeepLower PeakEdit PeakPack PeakBatch PeakMachine
  DepthFloor MarkerCount MarkerModel WinnerCount WinnerLower TwoSide.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := (PeakMachine.total 1 2).
Local Abbreviation inc := DeepPoint.add.
Local Abbreviation x := (VLParam 0).

Definition shield i j u :=
  VLMax (VLIMax u (VLMax x (VLParam i)))
        (VLIMax (inc 6 (VLParam j)) (VLParam j)).

Definition wall i j := shield i j (PeakEdit.ref 1 2).
Definition cut i j w n := shield i j (PeakEdit.change 1 2 (true,(w,n))).

Lemma wall_no i j : TwoSide.pair i j -> ~total (wall i j).
Proof.
  intros [[-> ->]|[-> ->]];apply TwoSide.high_no;vm_compute;repeat split;lia.
Qed.

Definition wing i j w n :=
  TwoSide.yes (cut i j w n) [1] (PeakBatch.ask 1 2 (true,(w,n))) (j-1).

Definition sees (p:list bool*nat) r :=
  code 4 r=fst p /\ val r (other 4 (snd p))<val r (peak 4).

Lemma ask i j w n D qs read : 6<=D -> works 1 2 D qs read ->
  TwoSide.pair i j -> wing i j w n -> exists r,In r qs /\ sees (w,n) r.
Proof.
  intros deep ok pair paid.
  destruct (PeakEdit.formed 1 2 (true,(w,n))) as [f e].
  assert (fw:vlevel_wf 4 (wall i j)).
  { destruct pair as [[-> ->]|[-> ->]];unfold wall,shield;
      split;[split;[exact f|split;cbn;lia]|split;cbn;lia|split;[exact f|split;cbn;lia]|split;cbn;lia]. }
  assert (fe:vlevel_wf 4 (cut i j w n)).
  { destruct pair as [[-> ->]|[-> ->]];unfold cut,shield;
      split;[split;[exact e|split;cbn;lia]|split;cbn;lia|split;[exact e|split;cbn;lia]|split;cbn;lia]. }
  assert (price:depth (cut i j w n)<=6).
  { unfold cut,shield,PeakEdit.change. cbn [depth].
    rewrite DepthFloor.edited. vm_compute;lia. }
  destruct (@DeepLower.distinguish 1 2 D qs read _ _ ok fe fw ltac:(lia)
    ltac:(change (6<=D);assumption) (@TwoSide.good _ _ _ _ fe paid) (wall_no pair))
    as (r & mem & diff).
  assert (d:PeakPack.seen 1 2 (true,(w,n)) r).
  { intro eq. unfold cut,wall,shield in diff. cbn [vlevel_eval] in diff. now rewrite eq in diff. }
  exists r. split;[exact mem|]. exact (proj2 (PeakPack.region d)).
Qed.

Definition other_two :=
  [([false;true;true;false],1); ([false;true;true;false],2);
   ([true;true;true;false],1); ([true;true;true;false],2); ([true;true;true;false],3)].

Definition with_y :=
  [([false;false;true;true],0); ([false;false;true;true],1);
   ([true;false;true;true],0); ([true;false;true;true],1); ([true;false;true;true],3)].

Definition with_z :=
  [([false;true;false;true],0); ([false;true;false;true],2);
   ([true;true;false;true],0); ([true;true;false;true],2); ([true;true;false;true],3)].

Definition all_tags := other_two ++ with_y ++ with_z.

Lemma from_wings i j p :
  TwoSide.pair i j -> In p (if i=?1 then with_y else with_z) -> wing i j (fst p) (snd p).
Proof.
  intros [[-> ->]|[-> ->]] [<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;repeat split;lia.
Qed.

Lemma listed p : In p other_two -> In (true,p) (MarkerCount.tickets 1 2).
Proof.
  intros [<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;intuition.
Qed.

Lemma cover D qs read p : 6<=D -> works 1 2 D qs read ->
  In p all_tags -> exists r,In r qs /\ sees p r.
Proof.
  intros deep ok mem. unfold all_tags in mem. rewrite !in_app_iff in mem.
  destruct p as [w i]. destruct mem as [other|[first|second]].
  - destruct (@DeepLower.ordinary 1 2 D qs read ltac:(lia) ltac:(change (4<D);lia)
      ok _ (listed other)) as (r & mr & diff).
    exists r. split;[assumption|exact (MarkerModel.exterior diff)].
  - exact (@ask 1 2 w i D qs read deep ok (or_introl (conj eq_refl eq_refl))
      (@from_wings 1 2 (w,i) (or_introl (conj eq_refl eq_refl)) first)).
  - exact (@ask 2 1 w i D qs read deep ok (or_intror (conj eq_refl eq_refl))
      (@from_wings 2 1 (w,i) (or_intror (conj eq_refl eq_refl)) second)).
Qed.

Definition mixed r :=
  let a:=0<?nth 0 r 0 in let b:=0<?nth 1 r 0 in let c:=0<?nth 2 r 0 in
  (a && b) || (b && c) || (c && a).

Lemma present p r : In p all_tags -> sees p r -> mixed r=true.
Proof.
  assert (msk:forall p,In p all_tags ->
     let a:=nth 3 (fst p) false in let b:=nth 2 (fst p) false in
     let c:=nth 1 (fst p) false in (a && b) || (b && c) || (c && a)=true).
  { intros item mem. cbn [all_tags other_two with_y with_z app In] in mem.
    repeat destruct mem as [<-|mem];try reflexivity;contradiction. }
  intros hit [eq _]. specialize (msk p hit). rewrite <-eq in msk. exact msk.
Qed.

Lemma unique p q r : sees p r -> sees q r -> p=q.
Proof.
  destruct p as [w i],q as [v j]. unfold sees;cbn [fst snd].
  intros [<- a] [<- b]. now rewrite (WinnerLower.unique a b).
Qed.

Lemma distinct : NoDup all_tags.
Proof.
  unfold all_tags,other_two,with_y,with_z. cbn [app].
  repeat constructor;cbn [In];intuition discriminate.
Qed.

Theorem fifteen D qs read : 6<=D -> works 1 2 D qs read ->
  15<=length (filter mixed qs).
Proof.
  intros deep ok. change (length all_tags<=length (filter mixed qs)).
  apply (@WinnerCount.pack _ _ sees _ distinct).
  - intros p q r _ _. exact (@unique p q r).
  - intros p hit. destruct (@cover D qs read p deep ok hit) as (r & mr & paid).
    exists r. split;[apply filter_In;split;[exact mr|exact (present hit paid)]|assumption].
Qed.

Print Assumptions wall_no.
Print Assumptions ask.
Print Assumptions from_wings.
Print Assumptions listed.
Print Assumptions cover.
Print Assumptions present.
Print Assumptions unique.
Print Assumptions distinct.
Print Assumptions fifteen.
