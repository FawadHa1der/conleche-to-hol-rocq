(** Recover CTL[0] directly at all three scratch-only callers of intern_ls. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLCapacityWords AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress
  AguaLFrontIdGet AguaLFrontPoolRoom AguaLPendingLqPath AguaLPendingPinReadLevel
  AguaLPendingSliceHandoff AguaLPendingSliceTrace AguaLPendingSliceCopies
  AguaLArenaWriteRecordValue AguaLProtectedControlCell AguaLPendingPoolLists
  AguaLPendingTempListAfterIw AguaLPendingTempListAfterPublishNode
  AguaCheckerSourcePart025 AguaCheckerSourcePart047 AguaCheckerSourcePart048 AguaCheckerSourceProgram AguaCheckerSourcePart041.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLCapacityWords AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress
  AguaLFrontIdGet AguaLFrontPoolRoom AguaLPendingLqPath
  AguaLPendingSliceHandoff AguaLPendingSliceTrace AguaLArenaWriteRecordValue AguaLProtectedControlCell.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiHot.
Local Notation P := AguaCheckerSourceProgram.
Lemma iw_closed : ControlClosed (W 0) (fun f => String.eqb f "iw_pool") P.
Proof. apply control_program_closed. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM invoke exec ld64 set64 add sub W U bound.
Lemma room fuel s n vs t :
  invoke P (exec P fuel) "pool_room" [n] s = Ok (vs,t) ->
  vs = [poolTop (heap s)] /\ poolTop (heap t) = add (poolTop (heap s)) n.
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingSliceCopies.direct_code Run)
    as (flag & last & Body & Values & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1315] in Body.
  cbn [bind step evalC evalCmp evalE evalArgs heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in Body.
  destruct (ld64 (heap s) (tier0 1) (W 0)) as [ptr|err] eqn:Read;
    cbn [bind step evalC evalCmp evalE evalArgs heap locals setHeap setLoc Nat.eqb] in Body;
    [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as Value.
  change (poolTop (heap s) = ptr) in Value. subst ptr.
  fold (poolTier (poolTop (heap s))) (poolIndex (poolTop (heap s))) in Body.
  set (m := heap s) in *. set (x := poolTop m) in *.
  cbn [evalBin bind] in Body.
  destruct (U (add x n) <? U x) eqn:Bound; cbn [bind] in Body;[discriminate|].
  destruct (U (len64 m (tierA 0 (poolTier x))) <? U (add (poolIndex x) n)) eqn:Space;
    cbn [bind] in Body;[discriminate|].
  destruct (bound (W 0) (words m (tier0 1))) eqn:Slot;cbn [bind] in Body;[|discriminate].
  injection Body as Signal Last. subst flag last t. split;[exact Values|].
  cbn [heap setHeap setLoc]. unfold poolTop at 1. apply read_word_here. exact Slot.
Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Scope := (AguaLPendingTempListAfterPublishNode.Scope input pins abiFuelM).
Local Notation plain := (AguaLPendingTempListAfterPublishNode.plain input pins abiFuelM).
Definition hot f := f = "intern_ls_iw" \/ f = "spn_ls" \/ f = "str_ls1".
Lemma iw k s : Scope "intern_ls_iw" k (body AguaCheckerSourceFn0822) s.
Proof.
  cbn [body AguaCheckerSourceFn0822].
  split;[apply plain;reflexivity|]. intros mid Run _.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & replies & after & Args & Call & End).
  cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst args mid.
  destruct (room _ _ _ _ _ Call) as [Returned Cursor]. subst replies.
  split;[apply plain;reflexivity|]. intros out Fill _.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Fill)
    as (params & back & last & Params & Copy & Final). subst out.
  pose proof (call_control_preserved _ _ _ _ "iw_pool" _ _ _ _ iw_closed eq_refl Copy) as Same.
  change (poolTop (heap last) = poolTop (heap after)) in Same.
  split;[|intros;apply plain;reflexivity].
  intros _ o n Eval _. cbn [evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl] in Eval.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Copy) in Eval.
  cbn [setLocs setLoc locals Nat.eqb hd tl] in Eval.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Call) in Eval.
  injection Eval as X Y. subst o n. exact (eq_trans Same Cursor).
Qed.
Local Ltac published :=
  split;[apply plain;reflexivity|];intros last Store _;
  cbn [step evalE bind] in Store;
  match type of Store with
  | context [bound ?i ?ws] => destruct (bound i ws) eqn:Slot; [|discriminate Store]
  end;
  injection Store as Eq;subst last;
  split;[|intros;apply plain;reflexivity];
  intros _ o n Eval _;cbn [evalArgs evalE bind setHeap locals] in Eval;
  injection Eval as X Y;subst o n;cbn [heap setHeap];unfold poolTop at 1;
  apply read_word_here;exact Slot.
Lemma span k s : Scope "spn_ls" k (body AguaCheckerSourceFn1531) s.
Proof.
  cbn [body AguaCheckerSourceFn1531].
  do 6 (split;[apply plain;reflexivity|];intros ? _ _). published.
Qed.
Lemma str k s : Scope "str_ls1" k (body AguaCheckerSourceFn1549) s.
Proof.
  cbn [body AguaCheckerSourceFn1549].
  do 5 (split;[apply plain;reflexivity|];intros ? _ _). published.
Qed.
Lemma reached owner n c s : At owner n c s ->
  hot owner -> match n with O => True | Datatypes.S k => Scope owner k c s end.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup]; intro Which.
  - destruct Which as [Bad|[Bad|Bad]];discriminate Bad.
  - exact (proj1 (IH Which)).
  - exact (proj2 (IH Which) mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 (IH Which))|exact (proj2 (IH Which))].
  - exact (plain _ _ _ _ (IH Which)).
  - destruct k;[exact I|exact (IH Which)].
  - destruct k;[exact I|]. destruct Which as [Iw|[Spn|Str]];subst f.
    + rewrite AguaLPendingTempListAfterIw.entry_code in Lookup.
      injection Lookup as Eq. subst fd. apply iw.
    + rewrite AguaLPendingPoolLists.lists_code in Lookup.
      injection Lookup as Eq. subst fd. apply span.
    + rewrite AguaLPendingPoolLists.str_code in Lookup.
      injection Lookup as Eq. subst fd. apply str.
Qed.
Theorem cursor owner k outputs args s o n :
  hot owner -> At owner (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok [o;n] -> n <> W 0 -> poolTop (heap s) = add o n.
Proof. intros Which Path. exact (reached _ _ _ _ Path Which eq_refl o n). Qed.
End Actual.
End AguaLPendingTempListPiHot.
Print Assumptions AguaLPendingTempListPiHot.cursor.
