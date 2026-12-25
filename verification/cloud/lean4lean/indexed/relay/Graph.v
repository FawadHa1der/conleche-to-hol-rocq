(** Nesting any positive number of identity applications in each
    body does not change the public graph threshold. The first
    wrapper forces an additional self-comparison for an empty word,
    but LetGraph.price shows that the existing bill covers it. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  ComposeTable AtomCost.
From Joint Require SeedInstall SpineInfer BottomCost BottomCheck BottomCompare
  BottomInfer BottomEntry HorizonAdmit AfterRun GateAdmit ComposeCert ComposeAdmit
  ComposeInfer BottomLevel BottomSelfBill CrossBase.
From Bridge Require Chronology Double.
From Joint Require Import BottomSelf.
From Joint Require ComposePublic.
From Zeta Require LetGraph.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition shell a x:=EApp (ELam NameAnon BDefault (paint a) (EBVar 0)) x.
Fixpoint stack k a x:=match k with 0=>x | S i=>shell a (stack i a x) end.
Section Depth.
Variable k:nat.

Definition tagged a w :=
  ELam NameAnon BDefault (paint a) (stack (S k) a (calls w (EBVar 0))).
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

Lemma prior a gs w i : i<length gs ->
  find_decl (index i) (rows a (w::gs))=find_decl (index i) (rows a gs).
Proof.
  intro lt. cbn [rows find_decl].
  change (decl_name (item a (length gs) w)) with (index (length gs)).
  now rewrite SeedInstall.distinct by lia.
Qed.

Lemma lookup a gs i : i<length gs ->
  exists w,find_decl (index i) (rows a gs)=Some (item a i w).
Proof.
  induction gs as [|w gs ih];cbn [length];intro lt;[lia|].
  destruct (Nat.eq_dec i (length gs)) as [->|neq].
  - exists w. cbn [rows find_decl]. change (decl_name (item a (length gs) w)) with (index (length gs)).
    now rewrite name_eqb_refl.
  - rewrite prior by lia. apply ih;lia.
Qed.

Lemma found a gs w : below (length gs) w ->
  Forall (SpineInfer.found (rows a gs)) (edges a w).
Proof.
  unfold edges. induction 1 as [|j u lt _ ih];constructor;[|exact ih].
  destruct (@lookup a gs j lt) as [v get]. exists exposed,(tagged a v). exact get.
Qed.

Lemma scope a w : Syntax.scoped 0 (tagged a w)=true.
Proof.
  assert (closed:forall y d,Syntax.scoped d (paint y)=true).
  { induction y as [i|x ix y iy];[reflexivity|].
    intro d. cbn [paint Syntax.scoped]. now rewrite ix,iy. }
  assert (all:forall h,Syntax.scoped 1 (stack h a (calls w (EBVar 0)))=true).
  { intro h. induction h as [|h ih].
    - induction w as [|j w ih];[reflexivity|exact ih].
    - cbn [stack shell Syntax.scoped]. now rewrite closed,ih. }
  unfold tagged. cbn [Syntax.scoped]. now rewrite closed,all.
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

Lemma ordinary a w h : is_eager_reduce_argument (stack h a (calls w (EBVar 0)))=false.
Proof. destruct h;[destruct w|];reflexivity. Qed.

Lemma one a env n g x r : is_eager_reduce_argument x=false -> r<=BottomCompare.bill a a ->
  BottomInfer.step env (S n) g x=BottomCost.answer (S n) (r,returns a) ->
  BottomInfer.step env (S n) g (shell a x)=
    BottomCost.answer (S n) (BottomCompare.bill a a,returns a).
Proof.
  intros ordinary_x le arg.
  unfold BottomInfer.step in *. cbn [shell infer_step].
  rewrite BottomView.sorted. cbn [Syntax.bind].
  rewrite CrossBase.whnf_sort by apply BottomLevel.checked.
  cbn [Syntax.bind nth_error push_binding bound_context binding_type].
  rewrite CrossBase.whnf_pi. cbn [Syntax.bind].
  rewrite arg. unfold BottomCost.answer. cbn [fst snd].
  destruct (Nat.leb_spec r (S n)) as [ok|late].
  - cbn [BottomCost.outcome Syntax.bind].
    unfold application_type_defeq. rewrite ordinary_x.
    pose proof (BottomCompare.compare env a a (S n) g) as cmp.
    unfold BottomCompare.conv in cmp. rewrite cmp,(proj2 (BottomCompare.agrees _ _) eq_refl).
    destruct (_<=?_);[|reflexivity].
    change (Accept (instantiate (Syntax.lift 1 0 (paint a)) x)=Accept (paint a)).
    unfold instantiate. now rewrite BottomView.lift,BottomView.subst.
  - now rewrite (proj2 (Nat.leb_gt (BottomCompare.bill a a) (S n)) ltac:(lia)).
Qed.

Lemma inner a gs w n h : below (length gs) w ->
  BottomInfer.step (rows a gs) (S n) (ctx [a])
    (stack (S h) a (calls w (EBVar 0)))=
  BottomCost.answer (S n) (BottomCompare.bill a a,returns a).
Proof.
  intro vis. induction h as [|h ih].
  - pose proof (@argument a gs w n vis) as arg.
    unfold ComposeInfer.sample_of in arg. rewrite (proj2 (ComposeInfer.inside _ _) vis) in arg.
    apply (@one a _ n _ _ (ComposeInfer.level a w));[exact (ordinary a w 0)| |exact arg].
    destruct w;cbn [ComposeInfer.level];lia.
  - apply (@one a _ n _ _ _ (ordinary a w (S h)) (Nat.le_refl _) ih).
Qed.

Lemma inference a gs w n : below (length gs) w ->
  infer (S (S n)) (rows a gs) [] empty_context (tagged a w)=
    if BottomCompare.bill a a<=?S n then Accept (paint (D a)) else Decline OutOfFuel.
Proof.
  intro vis. pose proof (@BottomInfer.binding (rows a gs) (S n) empty_context a _
    (BottomCompare.bill a a,returns a) (@inner a gs w n k vis)) as eq.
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
  unfold ComposeAdmit.test. rewrite (proj2 (ComposeInfer.inside _ _) vis),LetGraph.price.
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

Lemma add a gs w f : below (length gs) w -> ComposeAdmit.price a w<=f ->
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

Theorem install a gs f : valid gs -> ComposeAdmit.limit a gs<=f ->
  check_declarations f [] (inputs a gs)=Accept (rows a gs).
Proof.
  induction gs as [|w gs ih];[reflexivity|].
  cbn [valid ComposeAdmit.limit inputs]. intros [ok prior] room.
  apply AfterRun.snoc. exists (rows a gs). split;[apply ih|apply add];auto;lia.
Qed.

Lemma bounded a gs w x :
  Chronology.uses (Chronology.present (rows a gs)) (calls w x) ->
  below (length gs) w.
Proof.
  rewrite Double.spell. intro used. apply Forall_forall. intros i mem.
  pose proof (@Chronology.references _ _ _ used (index i) (in_map index w i mem)) as yes.
  destruct (lt_dec i (length gs)) as [lt|late];[exact lt|]. exfalso. apply yes.
  apply absent. lia.
Qed.

Lemma written P a x h : Chronology.uses P (stack h a x) -> Chronology.uses P x.
Proof. induction h;[trivial|intros [_ ok];now apply IHh]. Qed.

Lemma required a gs w f :
  check f (rows a gs) [] empty_context (tagged a w) (paint (D a))=Accept tt ->
  below (length gs) w /\ ComposeAdmit.price a w<=f.
Proof.
  intro hit. pose proof (@Chronology.checked _ _ _ _ _ _ _ hit) as used.
  assert (vis:below (length gs) w) by exact (@bounded a gs w (EBVar 0) (@written (Chronology.present (rows a gs)) a (calls w (EBVar 0)) (S k) (proj2 used))).
  split;[exact vis|].
  destruct f as [|[|n]].
  - unfold check in hit. rewrite BottomCheck.sort in hit. discriminate.
  - unfold check in hit. rewrite BottomCheck.sort in hit. discriminate.
  - rewrite (@checking a gs w n vis),ComposeAdmit.checking in hit.
    change ((if ComposeAdmit.test (length gs) w
             then if ComposeAdmit.price a w<=?S (S n) then Accept tt else Decline OutOfFuel
             else Reject UnknownConstant)=Accept tt) in hit.
    destruct (ComposeAdmit.test _ _);[|discriminate].
    destruct (Nat.leb_spec (ComposeAdmit.price a w) (S (S n)));[assumption|discriminate].
Qed.

Lemma insert a gs w f out :
  admit f (rows a gs) (ask a (length gs) w)=Accept out <->
  below (length gs) w /\ ComposeAdmit.price a w<=f /\ out=rows a (w::gs).
Proof.
  split.
  - intro ok. pose proof ok as raw. unfold ask,exposed,submit,admit in raw.
    apply Chronology.bind_ok in raw as (u & _ & raw).
    apply Chronology.bind_ok in raw as (v & _ & raw).
    apply Chronology.bind_ok in raw as ([] & hit & _).
    destruct (@required a gs w f hit) as [vis fee]. split;[exact vis|]. split;[exact fee|].
    rewrite (@add a gs w f vis fee) in ok. now injection ok.
  - intros [vis [fee ->]]. exact (@add a gs w f vis fee).
Qed.

Theorem public a gs f out :
  check_declarations f [] (inputs a gs)=Accept out <->
  valid gs /\ ComposeAdmit.limit a gs<=f /\ out=rows a gs.
Proof.
  split;[|intros [ok [fee ->]];now apply install].
  induction gs as [|w gs ih] in out|-*.
  - intro eq. injection eq as <-. split;[exact I|split;[apply Nat.le_0_l|reflexivity]].
  - cbn [inputs valid ComposeAdmit.limit]. rewrite AfterRun.snoc,Nat.max_lub_iff.
    intros (mid & old & one). apply ih in old as [ok [room ->]]. apply insert in one. tauto.
Qed.

Lemma same b gs w f : below (length gs) w ->
  check f (rows (D b) gs) [] empty_context (calls w (body (ident b))) (paint (D b))=
  check f (table (D b) gs) [] empty_context (calls w (body (ident b))) (paint (D b)).
Proof.
  intro ok. rewrite (spine (D b)).
  rewrite (@SpineInfer.checking _ _ [] _ _ _ (@found (D b) gs w ok)),
    (@SpineInfer.checking _ _ [] _ _ _ (@ComposeTable.found (D b) gs w ok)).
  reflexivity.
Qed.

Theorem query b gs w f :
  check f (rows (D b) gs) [] empty_context (calls w (body (ident b))) (paint (D b))=Accept tt <->
  below (length gs) w /\ ComposePublic.price b w<=f.
Proof.
  split.
  - intro hit. pose proof (@bounded _ _ _ _ (@Chronology.checked _ _ _ _ _ _ _ hit)) as ok.
    rewrite (@same b gs w f ok) in hit. now apply ComposePublic.accepted.
  - intros [vis fee]. rewrite (@same b gs w f vis). now apply ComposePublic.accepted.
Qed.

Theorem site b gs w f :
  (check_declarations f [] (inputs (D b) gs)=Accept (rows (D b) gs) /\
   check f (rows (D b) gs) [] empty_context (calls w (body (ident b))) (paint (D b))=Accept tt) <->
  valid gs /\ below (length gs) w /\ ComposePublic.charge b gs w<=f.
Proof. unfold ComposePublic.charge. rewrite public,query,Nat.max_lub_iff. tauto. Qed.

End Depth.

Print Assumptions size.
Print Assumptions absent.
Print Assumptions fresh.
Print Assumptions prior.
Print Assumptions lookup.
Print Assumptions found.
Print Assumptions scope.
Print Assumptions argument.
Print Assumptions ordinary.
Print Assumptions one.
Print Assumptions inner.
Print Assumptions inference.
Print Assumptions checking.
Print Assumptions add.
Print Assumptions install.
Print Assumptions bounded.
Print Assumptions written.
Print Assumptions required.
Print Assumptions insert.
Print Assumptions public.
Print Assumptions same.
Print Assumptions query.
Print Assumptions site.
