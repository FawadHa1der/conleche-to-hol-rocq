(** Every discounted peak is attained by an admitted table on
    every domain. Append a fresh terminal to an optimal forwarding
    graph and make that terminal the last query call. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  PickTable NeutralRead NeutralCost NeutralBound NeutralAdmit NeutralBatch.
From Joint Require ComposeOpt ComposeMax AppendPickCore SeedInstall NeutralBoundPeak PickAdmit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition inject d : summary := (d,[]).
Definition embed (gs:graph) : rows := map (@Some word) gs.
Definition finish gs := None::embed gs.

Lemma lookup ds i : nth i (map inject ds) zero=inject (nth i ds 0).
Proof. change zero with (inject 0). now apply map_nth. Qed.
Lemma plain ds w : plan (map inject ds) w=inject (pay ds w).
Proof.
  induction w as [|i w ih];[reflexivity|].
  cbn [plan]. rewrite lookup,ih. reflexivity.
Qed.
Lemma summaries gs : costs (embed gs)=map inject (scores gs).
Proof.
  induction gs as [|w gs ih];[reflexivity|]. unfold embed in *.
  cbn [map costs scores]. rewrite ih,map_app. cbn [charge]. rewrite plain. reflexivity.
Qed.
Lemma end_call ds w : below (length ds) w ->
  plan (map inject ds++[(0,[length ds])]) (w++[length ds])=(pay ds w,[length ds]).
Proof.
  induction 1 as [|i w lt _ ih].
  - cbn [plan List.app]. rewrite app_nth2,length_map,Nat.sub_diag by (rewrite length_map;lia).
    reflexivity.
  - cbn [plan List.app]. rewrite app_nth1 by (rewrite length_map;lia).
    rewrite lookup,ih. reflexivity.
Qed.
Lemma terminal gs w : below (length gs) w ->
  plan (costs (finish gs)) (w++[length gs])=(pay (scores gs) w,[length gs]).
Proof.
  intro small. unfold finish. cbn [costs charge]. rewrite summaries.
  unfold embed. rewrite length_map.
  pose proof (@end_call (scores gs) w ltac:(now rewrite scores_length)) as step.
  now rewrite scores_length in step.
Qed.
Lemma erasure gs : erase (embed gs)=gs.
Proof. induction gs as [|w gs ih];[reflexivity|]. change (w::erase (embed gs)=w::gs). now rewrite ih. Qed.
Lemma valid_order xs : valid (erase xs) -> ordered [] xs.
Proof.
  induction xs as [|[w|] xs ih];[intro;exact I| |];intros [small ok];split;try (now apply ih).
  - rewrite app_nil_r. change (below (length (erase xs)) w) in small.
    unfold erase in small. now rewrite length_map in small.
  - exact I.
Qed.
Lemma in_scope xs n : ordered [] xs -> length xs<=n -> Forall (bound n) xs.
Proof.
  induction xs as [|o xs ih];[intros;constructor|].
  intros [ok prev] len. cbn [length] in len. constructor;[|apply ih;auto;lia].
  rewrite app_nil_r in ok. destruct o as [w|];[|exact I].
  unfold bound in *. eapply Forall_impl;[|exact ok]. cbn;intros;lia.
Qed.

Definition names n := map index (seq 0 n).
Lemma length_names n : length (names n)=n.
Proof. unfold names. now rewrite length_map,length_seq. Qed.
Lemma position n i : i<n -> at_name (names n) i=index i.
Proof.
  intro lt. unfold names,at_name.
  rewrite (@nth_indep name (map index (seq 0 n)) i NameAnon (index 0))
    by (rewrite length_map,length_seq;lia).
  rewrite map_nth,seq_nth by assumption. reflexivity.
Qed.
Lemma separate_names n : separate (names n).
Proof.
  rewrite <-AppendPickCore.unique,length_names. intros i j lt le.
  rewrite !position by lia. intro same.
  pose proof (@SeedInstall.distinct i j ltac:(lia)) as ne.
  rewrite same,name_eqb_refl in ne. discriminate.
Qed.
Lemma installable a xs : valid (erase xs) ->
  let ns:=names (length xs) in let out:=install ns a [] [] xs in
  check_declarations (limit a xs) [] (requests ns a [] xs)=Accept out /\
  accept ns a out=Some xs.
Proof.
  intros ok ns out. pose proof (@valid_order xs ok) as good.
  assert (len:length (xs++[])=length ns) by (unfold ns;rewrite app_nil_r,length_names;reflexivity).
  pose proof (@in_scope xs (length ns) good ltac:(rewrite app_nil_r in len;lia)) as all.
  assert (sep:separate ns) by apply separate_names.
  assert (checked:check_declarations (limit a xs) [] (requests ns a [] xs)=Accept out).
  { apply (proj2 (@NeutralBatch.public ns a [] [] xs _ out sep I len all)).
    split;[intros i _ _;reflexivity|]. split.
    - intros i _ lt. unfold ns in *. rewrite length_names in lt. rewrite position by assumption. reflexivity.
    - auto. }
  split;[assumption|]. pose proof (@selected ns a [] [] xs _ out sep I len all checked) as read.
  now rewrite app_nil_r in read.
Qed.

Theorem exact n a : exists xs w i,
  budget xs w=n+2 /\ below (length xs) w /\
  plan (costs xs) w=(ComposeOpt.peak n,[i]) /\
  let ns:=names (length xs) in let out:=install ns a [] [] xs in
  check_declarations (limit a xs) [] (requests ns a [] xs)=Accept out /\
  accept ns a out=Some xs.
Proof.
  destruct (ComposeMax.optimal n) as (gs & w & ok & small & _ & _ & size & price).
  exists (finish gs),(w++[length gs]),(length gs).
  assert (shape:erase (finish gs)=[]::gs).
  { change ([]::erase (embed gs)=[]::gs). now rewrite erasure. }
  split.
  - unfold budget. rewrite shape,length_app. cbn [ComposeData.size length]. lia.
  - split.
    + unfold finish,embed. cbn [length]. rewrite length_map. apply Forall_app. split.
      * eapply Forall_impl;[|exact small]. cbn;intros;lia.
      * constructor;[lia|constructor].
    + split;[rewrite terminal,price by assumption;reflexivity|].
      apply installable. rewrite shape. split;[constructor|assumption].
Qed.

Print Assumptions lookup.
Print Assumptions plain.
Print Assumptions summaries.
Print Assumptions end_call.
Print Assumptions terminal.
Print Assumptions erasure.
Print Assumptions valid_order.
Print Assumptions in_scope.
Print Assumptions length_names.
Print Assumptions position.
Print Assumptions separate_names.
Print Assumptions installable.
Print Assumptions exact.
