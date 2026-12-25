(** Let-bound application words. A let adds a self-comparison of
    the intermediate type, even on the empty word. We account for
    that comparison, including the finite alpha comparison budget. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  ComposeTable AtomCost.
From Joint Require SeedInstall SpineInfer BottomCost BottomCheck BottomCompare
  BottomInfer BottomEntry HorizonAdmit AfterRun GateAdmit ComposeCert ComposeAdmit
  ComposeInfer BottomLevel BottomSelfBill CrossBase.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition tagged a w :=
  ELam NameAnon BDefault (paint a) (ELet NameAnon (paint a) (calls w (EBVar 0)) (EBVar 0) false).
Definition item a j w := entry exposed (index j) [] (paint (D a)) (tagged a w).
Definition ask a j w := submit exposed (index j) [] (paint (D a)) (tagged a w).
Fixpoint rows a (gs:graph) :=
  match gs with []=>[] | w::xs=>item a (length xs) w::rows a xs end.
Fixpoint inputs a (gs:graph) :=
  match gs with []=>[] | w::xs=>inputs a xs++[ask a (length xs) w] end.

Lemma size a gs : length (rows a gs)=length gs.
Proof. induction gs;[reflexivity|cbn [rows length];congruence]. Qed.

Lemma absent a gs i : length gs<=i -> find_decl (index i) (rows a gs)=None.
Proof.
  induction gs as [|w gs ih];[reflexivity|].
  cbn [length rows find_decl]. intro late.
  change (decl_name (item a (length gs) w)) with (index (length gs)).
  rewrite SeedInstall.distinct by lia. apply ih. lia.
Qed.

Lemma fresh a gs : find_decl (index (length gs)) (rows a gs)=None.
Proof. apply absent. lia. Qed.

Lemma found a gs w : below (length gs) w ->
  Forall (SpineInfer.found (rows a gs)) (edges a w).
Proof.
  unfold edges. induction 1 as [|j u lt _ ih];constructor;[|exact ih].
  clear ih. induction gs as [|v gs smaller];[inversion lt|].
  cbn [length] in lt. change (SpineInfer.found
     (item a (length gs) v::rows a gs) (edge a j)).
  destruct (Nat.eq_dec j (length gs)) as [->|neq].
  - exists exposed,(tagged a v). cbn [SpineInfer.key edge find_decl].
    change (decl_name (item a (length gs) v)) with (index (length gs)).
    now rewrite name_eqb_refl.
  - destruct (smaller ltac:(lia)) as (s & val & get).
    exists s,val. cbn [SpineInfer.key edge find_decl].
    change (decl_name (item a (length gs) v)) with (index (length gs)).
    now rewrite SeedInstall.distinct by lia.
Qed.

Lemma scope a w : Syntax.scoped 0 (tagged a w)=true.
Proof.
  assert (closed:forall y d,Syntax.scoped d (paint y)=true).
  { induction y as [i|x ix y iy];[reflexivity|].
    intro d. cbn [paint Syntax.scoped]. now rewrite ix,iy. }
  unfold tagged. cbn [Syntax.scoped]. rewrite !closed.
  induction w as [|j w ih];[reflexivity|exact ih].
Qed.

(** On the self-comparison of a painted tree, one extra unit
    at entry passes through to one extra unit at exit. *)
Lemma more a n m : core_alpha n (paint a) (paint a)=(true,m) ->
  core_alpha (S n) (paint a) (paint a)=(true,S m).
Proof.
  induction a as [i|x ix y iy] in n,m|-*.
  - destruct n as [|[|[|n]]];try discriminate. intros [= <-]. reflexivity.
  - destruct n as [|n];[discriminate|].
    cbn [paint core_alpha].
    destruct (core_alpha n (paint x) (paint x)) as [[|] k] eqn:done;[|discriminate].
    rewrite (ix _ _ done). apply iy.
Qed.

Lemma alpha a : core_alpha_eq (paint (D a)) (paint (D a))=true ->
  core_alpha_eq (paint a) (paint a)=true.
Proof.
  unfold core_alpha_eq. cbn [D paint core_alpha].
  destruct (core_alpha 255 (paint a) (paint a)) as [[|] k] eqn:done;[|discriminate].
  intros _. rewrite (@more a 255 k done). reflexivity.
Qed.

Theorem price a w :
  ComposeAdmit.price a w=Nat.max (S (BottomCompare.bill a a)) (BottomCompare.bill (D a) (D a)).
Proof.
  pose proof (BottomSelfBill.positive a a).
  unfold ComposeAdmit.price. destruct w;cbn [ComposeInfer.level];[|lia].
  unfold D. cbn [BottomCompare.bill]. rewrite (proj2 (BottomCompare.agrees _ _) eq_refl).
  destruct (core_alpha_eq (paint (arr a a)) (paint (arr a a))) eqn:ok.
  - apply alpha in ok. destruct a as [i|x y];[reflexivity|].
    cbn [BottomCompare.bill]. now rewrite ok.
  - lia.
Qed.

Lemma argument a gs w n : below (length gs) w ->
  BottomInfer.step (rows a gs) (S n) (ctx [a]) (calls w (EBVar 0))=
    BottomCost.answer (S n) (ComposeInfer.sample_of a gs w).
Proof.
  intro ok. unfold ComposeInfer.sample_of. rewrite (proj2 (ComposeInfer.inside _ _) ok).
  change (BottomInfer.step (rows a gs) (S n) (ctx [a]) (calls w (body (var 0)))=
    BottomCost.answer (S n) (ComposeInfer.level a w,returns a)).
  rewrite (spine a),(@SpineInfer.step _ _ [a] (var 0) (S n) (@found a gs w ok)),
    ComposeInfer.cost. reflexivity.
Qed.

Lemma inner a gs w n : below (length gs) w ->
  BottomInfer.step (rows a gs) (S n) (ctx [a])
    (ELet NameAnon (paint a) (calls w (EBVar 0)) (EBVar 0) false)=
  BottomCost.answer (S n) (BottomCompare.bill a a,returns a).
Proof.
  intros vis. pose proof (@argument a gs w n vis) as arg.
  unfold ComposeInfer.sample_of in arg. rewrite (proj2 (ComposeInfer.inside _ _) vis) in arg.
  unfold BottomInfer.step in *. cbn [infer_step].
  rewrite BottomView.sorted. cbn [Syntax.bind].
  rewrite CrossBase.whnf_sort by apply BottomLevel.checked.
  rewrite arg. unfold BottomCost.answer. cbn [fst snd].
  destruct (Nat.leb_spec (ComposeInfer.level a w) (S n)) as [le|lt].
  - cbn [BottomCost.outcome Syntax.bind].
    pose proof (BottomCompare.compare (rows a gs) a a (S n) (ctx [a])) as cmp.
    unfold BottomCompare.conv in cmp. rewrite cmp,(proj2 (BottomCompare.agrees _ _) eq_refl).
    destruct (_<=?_);[|reflexivity].
    change (Accept (instantiate (Syntax.lift 1 0 (paint a)) (calls w (EBVar 0)))=Accept (paint a)).
    unfold instantiate. now rewrite BottomView.lift,BottomView.subst.
  - assert (late:S n<BottomCompare.bill a a) by (destruct w;cbn [ComposeInfer.level] in lt;lia).
    now rewrite (proj2 (Nat.leb_gt _ _) late).
Qed.

Lemma inference a gs w n : below (length gs) w ->
  infer (S (S n)) (rows a gs) [] empty_context (tagged a w)=
    if BottomCompare.bill a a<=?S n then Accept (paint (D a)) else Decline OutOfFuel.
Proof.
  intro vis. pose proof (@BottomInfer.binding (rows a gs) (S n) empty_context a _
    (BottomCompare.bill a a,returns a) (@inner a gs w n vis)) as eq.
  change (infer (S (S n)) (rows a gs) [] empty_context (tagged a w)=
    BottomCost.answer (S n) (bind_cost a (BottomCompare.bill a a,returns a))) in eq.
  rewrite eq. unfold BottomCost.answer,bind_cost. cbn [fst snd].
  rewrite Nat.max_r by apply BottomSelfBill.positive. reflexivity.
Qed.

Lemma checking a gs w n : below (length gs) w ->
  check (S (S n)) (rows a gs) [] empty_context (tagged a w) (paint (D a))=
  check (S (S n)) (table a gs) [] empty_context (value a w) (paint (D a)).
Proof.
  intros vis. rewrite ComposeAdmit.checking.
  unfold ComposeAdmit.test. rewrite (proj2 (ComposeInfer.inside _ _) vis),price.
  unfold check. rewrite BottomCheck.sort. cbn [Syntax.bind Nat.leb].
  rewrite (@inference a gs w n vis).
  destruct (Nat.leb_spec (BottomCompare.bill a a) (S n)) as [le|late].
  - cbn [Syntax.bind]. rewrite BottomCheck.conversion,(proj2 (BottomCompare.agrees _ _) eq_refl).
    destruct (Nat.leb_spec (BottomCompare.bill (D a) (D a)) (S (S n))),
      (Nat.leb_spec (Nat.max (S (BottomCompare.bill a a)) (BottomCompare.bill (D a) (D a))) (S (S n)));
      try lia;reflexivity.
  - destruct (Nat.leb_spec (Nat.max (S (BottomCompare.bill a a)) (BottomCompare.bill (D a) (D a))) (S (S n)));
      [lia|reflexivity].
Qed.

Lemma insert a gs w f : below (length gs) w -> ComposeAdmit.price a w<=f ->
  admit f (rows a gs) (ask a (length gs) w)=Accept (rows a (w::gs)).
Proof.
  intros ok free. unfold ask,exposed,submit,admit.
  rewrite BottomEntry.head,fresh,HorizonAdmit.ordinary by reflexivity.
  assert (enough:2<=f) by exact (Nat.le_trans _ _ _ (ComposeAdmit.two a w) free).
  rewrite (proj2 (Nat.leb_le _ _) enough). cbn [Syntax.bind].
  destruct f as [|[|n]];[lia|lia|].
  rewrite scope,(@checking a gs w n ok),ComposeAdmit.checking.
  unfold ComposeAdmit.test. rewrite (proj2 (Nat.leb_le _ _) enough),
    (proj2 (ComposeInfer.inside _ _) ok),(proj2 (Nat.leb_le _ _) free). reflexivity.
Qed.

Theorem public a gs f : valid gs -> ComposeAdmit.limit a gs<=f ->
  check_declarations f [] (inputs a gs)=Accept (rows a gs).
Proof.
  induction gs as [|w gs ih];[reflexivity|].
  cbn [valid ComposeAdmit.limit inputs]. intros [ok prior] room.
  apply AfterRun.snoc. exists (rows a gs). split;[apply ih|apply insert];auto;lia.
Qed.

Print Assumptions size.
Print Assumptions absent.
Print Assumptions fresh.
Print Assumptions found.
Print Assumptions scope.
Print Assumptions more.
Print Assumptions alpha.
Print Assumptions price.
Print Assumptions argument.
Print Assumptions inner.
Print Assumptions inference.
Print Assumptions checking.
Print Assumptions insert.
Print Assumptions public.
