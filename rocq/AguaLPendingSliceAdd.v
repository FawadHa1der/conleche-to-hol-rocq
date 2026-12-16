(** Both tiers of the five fixed-width binary loops and nat_mul.
    The unsigned tests constrain even wrapped input length sums.
    No equivalence between machine naturals and mathematical naturals
    is needed for a cursor capacity statement. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaPool
  AguaLArenaSlots AguaLStrLs1Pool AguaLPendingPoolAdd AguaLPendingPoolMul
  AguaLPendingSliceDirect AguaLPendingSliceGuards
  AguaCheckerSourceProgram AguaCheckerSourcePart032 AguaCheckerSourcePart033
  AguaCheckerSourcePart034 AguaCheckerSourcePart035.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaPool
  AguaLArenaSlots AguaLPendingPoolAdd AguaLPendingSliceGuards.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceAdd.
Local Notation P := AguaCheckerSourceProgram.
Definition regs := [4%nat;5%nat].
Definition Shape op name :=
  exists fd test work, lookup P name = Some fd /\ body fd = reserve op test work /\
    protected regs (written op work) = true.
Local Ltac shape fd := exists fd; do 2 eexists; split; [reflexivity|]; split;reflexivity.
Lemma addition : Shape Sum "nat_add".
Proof. shape AguaCheckerSourceFn1054. Qed.
Lemma subtraction : Shape Difference "nat_sub".
Proof. shape AguaCheckerSourceFn1118. Qed.
Lemma conjunction : Shape Logic "nat_land".
Proof. shape AguaCheckerSourceFn1080. Qed.
Lemma disjunction : Shape Logic "nat_lor".
Proof. shape AguaCheckerSourceFn1085. Qed.
Lemma exclusive : Shape Logic "nat_xor".
Proof. shape AguaCheckerSourceFn1124. Qed.
Lemma mul_layout : exists a b,
  body AguaCheckerSourceFn1089 = AguaLPendingPoolMul.reserve (AguaLPendingPoolMul.multiply a b) /\
  protected regs (Seq a b) = true.
Proof.
  cbn [body AguaCheckerSourceFn1089].
  unfold AguaLPendingPoolMul.reserve,AguaLPendingPoolMul.multiply,AguaLPendingPoolMul.finish.
  do 2 eexists. split;reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke X64Words.eqb.
Lemma fit op room n : evalCmp (guardCmp op) room n = false ->
  U (width op n) <= U room.
Proof.
  intro Guard. destruct op; cbn [guardCmp evalCmp width] in Guard |- *.
  - apply Z.leb_gt in Guard. pose proof (U_range room). pose proof (U_range n).
    rewrite add_unsigned,one_unsigned,Z.mod_small;lia.
  - exact (proj1 (Z.ltb_ge _ _) Guard).
  - exact (proj1 (Z.ltb_ge _ _) Guard).
Qed.
Lemma finish_safe op k s :
  locals s 4 = poolTop (heap s) ->
  U (width op (locals s 5)) <= U (free (heap s)) ->
  Safe k (finish op) s.
Proof.
  intros Top Guard. destruct op.
  - split;[exact I|]. intros t Run. apply AguaLPendingSliceGuards.publish.
    exact (trim _ s t (Binary BAdd (Var 5) (Const (W 1))) (add (locals s 5) (W 1)) Top eq_refl Guard Run).
  - split; [split;exact I|]. intros t Run. apply AguaLPendingSliceGuards.publish.
    cbn [step evalC evalE evalCmp bind] in Run.
    destruct (X64Words.eqb (locals s 7) (W 0)); cbn [negb bind] in Run.
    + apply (trim (Nat.pred k) s t (Var 5) (locals s 5) Top eq_refl Guard). exact Run.
    + injection Run as Eq. subst t. split;[exact Top|].
      change (U (W 0) <= U (free (heap s))). rewrite zero_unsigned. exact (proj1 (U_range _)).
  - split;[exact I|]. intros t Run. apply AguaLPendingSliceGuards.publish.
    exact (trim _ s t (Var 5) (locals s 5) Top eq_refl Guard Run).
Qed.
Lemma work_safe op c k s :
  protected regs c = true -> locals s 4 = poolTop (heap s) ->
  U (width op (locals s 5)) <= U (free (heap s)) ->
  Safe k (Seq c (finish op)) s.
Proof.
  intros Clean Top Guard. split;[exact (ordinary k regs c s Clean)|]. intros t Run.
  destruct (transfer _ _ _ _ _ Clean Run) as [Loc [Still Space]]. apply finish_safe.
  - rewrite (Loc 4%nat (or_introl eq_refl)),Still. exact Top.
  - rewrite (Loc 5%nat (or_intror (or_introl eq_refl))),Space. exact Guard.
Qed.
Lemma checked op work k s :
  protected regs (written op work) = true ->
  locals s 4 = poolTop (heap s) ->
  locals s (register op) = poolTier (poolTop (heap s)) ->
  locals s (Datatypes.S (register op)) = poolIndex (poolTop (heap s)) ->
  Safe k (check op work) s.
Proof.
  intros Clean Top Tier Index. unfold check. apply after_guard. intro Run.
  cbn [evalC evalE bind] in Run. rewrite Tier,Index in Run. injection Run as Guard.
  pose proof (work_safe op _ k s Clean Top (fit op _ _ Guard)) as Done.
  destruct op;[apply group;exact Done|exact Done|exact Done].
Qed.
Local Ltac assign :=
  let t := fresh "mid" in let H := fresh "Set" in let Eq := fresh "Eq" in
  split;[exact I|];intros t H;cbn [step evalE bind] in H;injection H as Eq;subst t.
Local Ltac start :=
  split;[exact I|];intros t Read;rewrite (AguaLPendingSliceDirect.loaded _ 4 _ _ Read);
  assign;assign;assign.
Lemma binary op name fd k s :
  Shape op name -> lookup P name = Some fd -> Safe k (body fd) s.
Proof.
  intros (decl & test & work & Code & Layout & Clean) Find.
  rewrite Code in Find. injection Find as Eq. subst fd. rewrite Layout. unfold reserve.
  destruct op; cbn [register].
  all: start;split;[split;exact I|].
  all: intros u Run; cbn [step] in Run;
    lazymatch type of Run with
    | context[evalC ?cond ?st] => destruct (evalC cond st) as [[|]|err]
    end; cbn [step bind evalE] in Run;[| |discriminate Run];
    injection Run as Last; subst u; (apply checked; [exact Clean|reflexivity|reflexivity|reflexivity]).
Qed.
Lemma multiply fd k s :
  lookup P "nat_mul" = Some fd -> Safe k (body fd) s.
Proof.
  intro Find. rewrite AguaLPendingPoolMul.code in Find. injection Find as Eq. subst fd.
  destruct mul_layout as [a [b [Layout Clean]]]. rewrite Layout.
  unfold AguaLPendingPoolMul.reserve. start. apply after_guard. intro Run.
  cbn [evalC evalE evalCmp bind heap locals setLoc Nat.eqb] in Run.
  injection Run as Guard.
  change ((U (sub (len64 (heap s) (tierA 0 (poolTier (poolTop (heap s)))))
    (sub (poolTop (heap s)) (evalBin BShl (poolTier (poolTop (heap s))) (W 40)))) <?
    U (add (locals s 1) (locals s 3))) = false) in Guard.
  rewrite AguaLStrLs1Pool.source_index in Guard. apply Z.ltb_ge in Guard.
  unfold AguaLPendingPoolMul.multiply. apply group.
  apply (work_safe Logic);[exact Clean|reflexivity|exact Guard].
Qed.
End AguaLPendingSliceAdd.
