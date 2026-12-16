(** A successful stack push cannot wrap its index. This follows from
    the executed unsigned comparison with Len64, including for a memory
    whose list length is not known to fit in one word. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLPendingPinReadLevel AguaLPendingWorkerGraphCode
  AguaLPendingStackWriters AguaLPendingStackSafe AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLPendingWorkerGraphCode AguaLPendingStackWriters AguaLPendingStackSafe.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingStackPush.
Local Notation P := AguaCheckerSourceProgram.
Lemma one : U (W 1) = 1. Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add set64 exec invoke ld64 ldc.

Definition Grows m t := U (top m) <= U (top t) /\ Prefix m t.
Lemma static m t : Frame m t -> Grows m t.
Proof. intros [Same Keep]. split;[rewrite Same;apply Z.le_refl|exact Keep]. Qed.
Lemma prior m t w : Grows m t -> Prefix t w -> Prefix m w.
Proof.
  intros [Le Before] After i Small. rewrite (After i (Z.lt_le_trans _ _ _ Small Le)).
  exact (Before i Small).
Qed.
Lemma room m j :
  (U (len64 m (tier0 145)) <=? U j) = false -> U j + 1 < wordModulus.
Proof.
  intro Test. apply Z.leb_gt in Test. pose proof (U_range (len64 m (tier0 145))). lia.
Qed.
Lemma succ j : U j + 1 < wordModulus -> U (add j (W 1)) = U j + 1.
Proof. intro Large. rewrite add_unsigned,one,Z.mod_small;[reflexivity|pose proof (U_range j);lia]. Qed.
Lemma first m j v : Frame m (set64 m (tier0 144) j v).
Proof.
  split;[unfold top|intros i _];apply read_word_set64_other;discriminate.
Qed.
Definition slot m j v := set64 m (tier0 145) j v.
Definition publish m a b := set64 (set64 m (tier0 1) (W 136) a) (tier0 1) (W 137) b.
Definition fits m a :=
  bound (W 137) (words (set64 m (tier0 1) (W 136) a) (tier0 1)) = true.
Lemma published m a b : fits m a -> top (publish m a b) = b.
Proof.
  unfold top,publish,fits. intro Inside.
  rewrite read_word_set64,X64Words.eqb_refl,Inside. reflexivity.
Qed.
Lemma same m a b i :
  readWord (publish m a b) (tier0 145) i = readWord m (tier0 145) i.
Proof.
  unfold publish. rewrite !read_word_set64_other by discriminate. reflexivity.
Qed.
Lemma push m j v : j = top m -> Frame m (slot m j v).
Proof.
  intros Eq. unfold slot. split.
  - unfold top. apply read_word_set64_other. discriminate.
  - intros i Small. apply read_word_set64_index. intro E. rewrite <- Eq, E in Small. lia.
Qed.
Lemma pushed m j v a b :
  j = top m -> b = add j (W 1) -> U j + 1 < wordModulus -> fits (slot m j v) a ->
  Grows m (publish (slot m j v) a b).
Proof.
  intros Start Inc Large Inside. split.
  - rewrite (published _ _ _ Inside),Inc,(succ _ Large),<-Start. lia.
  - intros i Small. rewrite same. exact (proj2 (push m j v Start) i Small).
Qed.

(** Inversion rules with arbitrary final signals. A successful guard
    or assignment always continues into the remaining instructions. *)
Lemma take_guard k test reason c s r t :
  step P (exec P k) (Seq (Ite test (Stop (Const reason)) Skip) c) s = Ok (r,t) ->
  evalC test s = Ok false /\ step P (exec P k) c s = Ok (r,t).
Proof.
  intro Run. cbn [step evalE] in Run.
  destruct (evalC test s) as [[|]|err] eqn:Test;cbn [bind] in Run;
    [discriminate|exact (conj eq_refl Run)|discriminate].
Qed.
Lemma take_assign k x e c s r t :
  step P (exec P k) (Seq (Assign x e) c) s = Ok (r,t) ->
  exists v, evalE e s = Ok v /\ step P (exec P k) c (setLoc s x v) = Ok (r,t).
Proof.
  intro Run. cbn [step] in Run. destruct (bind_ok Run) as [[sig u] [First Rest]].
  destruct (bind_ok First) as [v [Read End]]. injection End as Eq Last. subst sig u.
  exists v. exact (conj Read Rest).
Qed.
Lemma take_store k a i e c s r t j v :
  step P (exec P k) (Seq (St64 a i e) c) s = Ok (r,t) ->
  evalE i s = Ok j -> evalE e s = Ok v ->
  bound j (words (heap s) (tier0 a)) = true /\
    step P (exec P k) c (setHeap s (set64 (heap s) (tier0 a) j v)) = Ok (r,t).
Proof.
  intros Run Index Value. cbn [step] in Run. destruct (bind_ok Run) as [[sig u] [First Rest]].
  rewrite Index in First. cbn [bind] in First. rewrite Value in First. cbn [bind] in First.
  destruct (bound j (words (heap s) (tier0 a)));[|discriminate].
  injection First as Eq Last. subst sig u. exact (conj eq_refl Rest).
Qed.
Lemma take_call k xs f es c s r t : Calls k ->
  step P (exec P k) (Seq (Call xs f es) c) s = Ok (r,t) ->
  ordinaryCall f || leaf f = true ->
  exists vs m, Frame (heap s) m /\
    step P (exec P k) c (setLocs (State m (locals s)) xs vs) = Ok (r,t).
Proof.
  intros Below Run Select. destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Run)
    as (u & First & Rest).
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ First)
    as (values & vs & mid & _ & Call & Last).
  pose proof (Below _ _ _ _ _ Select Call) as Keep.
  pose proof (@invoke_locals _ _ _ _ _ _ _ Call) as Back.
  subst u. destruct mid as [m l]. cbn [locals] in Back. subst l.
  exists vs,m. exact (conj Keep Rest).
Qed.
Lemma take_return k es s r t :
  step P (exec P k) (Return es) s = Ok (r,t) -> t = s.
Proof.
  intro Run. cbn [step] in Run. destruct (bind_ok Run) as [vs [_ End]].
  injection End as Eq Last. exact (eq_sym Last).
Qed.
End AguaLPendingStackPush.
Print Assumptions AguaLPendingStackPush.pushed.
