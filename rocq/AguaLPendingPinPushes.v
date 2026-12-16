(** All nineteen actual pin insertion procedures have the exact disjoint
    constructor footprint, including the grow branches. For layouts with no
    derived column, 63 is a conservative extra allowance. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinEffects AguaLExtraProtectedWrites
  AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame
  AguaCheckerSourceProgram AguaCheckerSourcePart001 AguaCheckerSourcePart004 AguaCheckerSourcePart011 AguaCheckerSourcePart016 AguaCheckerSourcePart022 AguaCheckerSourcePart027 AguaCheckerSourcePart028 AguaCheckerSourcePart029 AguaCheckerSourcePart032 AguaCheckerSourcePart037 AguaCheckerSourcePart038 AguaCheckerSourcePart041 AguaCheckerSourcePart047 AguaCheckerSourcePart050 AguaCheckerSourcePart053.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinEffects AguaLExtraProtectedWrites
  AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinPushes.
Local Notation P := AguaCheckerSourceProgram.

Definition procedure c := match c with
  | CLit => "lit_push"
  | CApp => "app_push"
  | CSort => "sort_push"
  | CConst => "const_push"
  | CLet => "letE_push"
  | CBVar => "bvar_push"
  | CFVar => "fvar_push"
  | CLam => "lam_push"
  | CForall => "forall_push"
  | CProj => "proj_push"
  | CZero => "zero_push"
  | CSucc => "succ_push"
  | CMax => "max_push"
  | CIMax => "imax_push"
  | CParam => "param_push"
  | CLevels => "ls_push"
  | CAnon => "nanon_push"
  | CStr => "nstr_push"
  | CNum => "nnum_push"
end.

Definition code c := match c with
  | CLit => AguaCheckerSourceFn0934
  | CApp => AguaCheckerSourceFn0032
  | CSort => AguaCheckerSourceFn1527
  | CConst => AguaCheckerSourceFn0353
  | CLet => AguaCheckerSourceFn0903
  | CBVar => AguaCheckerSourceFn0131
  | CFVar => AguaCheckerSourceFn0538
  | CLam => AguaCheckerSourceFn0885
  | CForall => AguaCheckerSourceFn0526
  | CProj => AguaCheckerSourceFn1332
  | CZero => AguaCheckerSourceFn1722
  | CSucc => AguaCheckerSourceFn1601
  | CMax => AguaCheckerSourceFn1028
  | CIMax => AguaCheckerSourceFn0725
  | CParam => AguaCheckerSourceFn1235
  | CLevels => AguaCheckerSourceFn0958
  | CAnon => AguaCheckerSourceFn1053
  | CStr => AguaCheckerSourceFn1222
  | CNum => AguaCheckerSourceFn1207
end.
Definition column c := match c with
  | CSucc => 55%nat
  | CMax => 56%nat
  | CIMax => 57%nat
  | CLevels => 58%nat
  | CSort => 59%nat
  | CConst => 60%nat
  | CFVar => 61%nat
  | _ => 63%nat
end.
Definition Footprint c := ExtraConstructorFrame c (column c).

Lemma covers f : In f pushes -> exists c, f = procedure c.
Proof.
  intros [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]]]]]]]]]]].
  - exists CApp. symmetry. exact E.
  - exists CBVar. symmetry. exact E.
  - exists CConst. symmetry. exact E.
  - exists CForall. symmetry. exact E.
  - exists CFVar. symmetry. exact E.
  - exists CIMax. symmetry. exact E.
  - exists CLam. symmetry. exact E.
  - exists CLet. symmetry. exact E.
  - exists CLit. symmetry. exact E.
  - exists CLevels. symmetry. exact E.
  - exists CMax. symmetry. exact E.
  - exists CAnon. symmetry. exact E.
  - exists CNum. symmetry. exact E.
  - exists CStr. symmetry. exact E.
  - exists CParam. symmetry. exact E.
  - exists CProj. symmetry. exact E.
  - exists CSort. symmetry. exact E.
  - exists CSucc. symmetry. exact E.
  - exists CZero. symmetry. exact E.
Qed.
Lemma source c : lookup P (procedure c) = Some (code c).
Proof. destruct c; reflexivity. Qed.

Lemma checked c : extraStoreWrites (recordArray (constructorSchema c))
  (slotArray (constructorSchema c)) (column c) (countAddress (constructorSchema c))
  (fun _ => false) (body (code c)) = true.
Proof. destruct c; vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem frame c k args s values t :
  invoke P (exec P k) (procedure c) args s = Ok (values,t) ->
  Footprint c (heap s) (heap t).
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ (source c) Run)
    as (flag & last & Body & _ & Final). subst t.
  assert (NoCalls : ExtraStoreProgram (recordArray (constructorSchema c))
    (slotArray (constructorSchema c)) (column c) (countAddress (constructorSchema c))
    (fun _ => false) P) by (intros f fd Impossible; discriminate).
  pose proof (@exec_extra_store_frame _ _ (column c) _ _ _ k
    (records_ctl_distinct _ (constructor_schema_wf c))
    (slots_ctl_distinct _ (constructor_schema_wf c))
    ltac:(destruct c; discriminate) NoCalls (body (code c)) _ _ _ (checked c) Body)
    as [Arrays Control _ _ Sizes].
  constructor.
  - intros a X R S Other. exact (Arrays a R S X Other).
  - exact Control.
  - exact (Sizes _).
Qed.

End AguaLPendingPinPushes.
Print Assumptions AguaLPendingPinPushes.covers
  AguaLPendingPinPushes.source
  AguaLPendingPinPushes.checked
  AguaLPendingPinPushes.frame.
