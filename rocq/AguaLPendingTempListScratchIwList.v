(** The actual source cells copied by iw_pool cover the fresh
    scratch list immediately before the intern_ls call. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPool AguaLArenaWriteRecord AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingPinReadLevel
  AguaLPendingPinReach AguaLPendingPinStack AguaLPendingTempListFresh
  AguaLPendingTempListAfterRomStack AguaLPendingTempListAfterRomCopy
  AguaLPendingTempHandles AguaLAbiLayout AguaLPendingTempListAfterIw
  AguaLPendingTempListScratchIwReady AguaLPendingTempListScratchIwCopy AguaLPendingTempListScratchIwParam AguaLPendingTempListCopy
  AguaCheckerSourceProgram AguaCheckerSourcePart025.
Import AguaLAbiLayout ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPool AguaLArenaWriteRecord AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingTempListFresh
  AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchIwList.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U abiFuelM exec invoke ld64 set64 bound.
Section Root.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "intern_ls")
  | _ => true
  end.
Fixpoint Scope (k:nat) c s {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      At "intern_ls_iw" (Datatypes.S k) a s -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => quiet a = true
  | Call _ f es => f = "intern_ls" -> forall o n,
      evalArgs es s = Ok [o;n] -> Payload (heap s) o n
  | _ => True
  end.
Lemma plain k c s : quiet c = true -> Scope k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe; cbn [quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B]. split;[exact (IHa _ _ A)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - exact Safe.
  - intro Eq. subst f. discriminate Safe.
Qed.
Lemma ready k s : Scope k (body AguaCheckerSourceFn0822) s.
Proof.
  cbn [body AguaCheckerSourceFn0822].
  split;[apply plain;reflexivity|]. intros mid _ _.
  split;[apply plain;reflexivity|]. intros last Run Path.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & vs & after & Args & Call & End).
  pose proof (AguaLPendingTempListScratchIwReady.ready _ _ _ _ _ _ _ _ Path Args) as Data.
  change (Ok [locals mid 0;locals mid 2;locals mid 1] = Ok args) in Args.
  injection Args as Eq. subst args last.
  pose proof (proj2 (AguaLPendingTempListScratchIwCopy.copy _ _ _ _ _ _ _
    (AguaLPendingTempListScratchIwParam.as_run _ _ _ _ _ _ Call) Data)) as Filled.
  split;[|intros;apply plain;reflexivity].
  intros _ o n Read. cbn [evalArgs evalE bind setLocs setLoc locals Nat.eqb] in Read.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Call) in Read.
  injection Read as Off Len. subst o n. exact (AguaLPendingTempListCopy.payload _ _ _ Filled).
Qed.
Lemma reached owner n c s : At owner n c s ->
  owner = "intern_ls_iw" -> match n with O => True | Datatypes.S k => Scope k c s end.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup]; intro Which.
  - discriminate Which.
  - exact (proj1 (IH Which)).
  - subst owner. exact (proj2 (IH eq_refl) mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 (IH Which))|exact (proj2 (IH Which))].
  - exact (plain _ _ _ (IH Which)).
  - destruct k;[exact I|exact (IH Which)].
  - subst f. rewrite AguaLPendingTempListAfterIw.entry_code in Lookup.
    injection Lookup as Eq. subst fd. destruct k;[exact I|exact (ready _ _)].
Qed.
Theorem payload k outputs args s o n :
  At "intern_ls_iw" (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok [o;n] -> Payload (heap s) o n.
Proof. intro Path. exact (reached _ _ _ _ Path eq_refl eq_refl o n). Qed.
End Root.
End AguaLPendingTempListScratchIwList.
Print Assumptions AguaLPendingTempListScratchIwList.payload.
