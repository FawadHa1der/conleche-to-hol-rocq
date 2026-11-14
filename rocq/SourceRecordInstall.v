(** Actual installStep for every record: execute valueStep or the complete
    cached immediate installer, then publish its concrete ordered delta. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreNative SourceIndex SourceTrustStage SourceCheckerSplit
 CachedState CachedPending CachedInstallDriver CachedImmediate CachedBlockTail SourceValueInstall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRecordInstall.
Import BlockInstallation CachedState.
Definition immediate mode fuel pins:=CachedImmediate.step mode fuel pins(CachedBlockTail.checkBlock mode fuel).
Definition Output:=(list ConstantInfo*list ProjTable*option SourceCheckerSplit.ValueGroup)%type.
Definition installStep mode fuel pins W d:Result Output:=
 match SourceValueInstall.valueStep W d with
 |Some(inr(ci,vg))=>ret([ci],[],Some vg)
 |Some(inl e)=>inl e
 |None=>match immediate mode fuel pins W d empty with
   |inl e=>inl e
   |inr(next,_)=>ret(rev(env_consts(SourceIndex.environment next)),rev(env_tables(SourceIndex.environment next)),None)
   end end.
Definition pushPending pend i v vg:=match vg with
 |Some group=>pend++[CachedPending.mkPending group i v]|None=>pend end.
Theorem none immediate i fe pend W d:SourceValueInstall.valueStep W d=None->
 CachedInstallDriver.step immediate i fe pend d=CachedInstallDriver.keep immediate fe pend d.
Proof.
 destruct d as[cv|cv value hint|cv value|cv value|kind|block np|kind cv];
 cbn[SourceValueInstall.valueStep CachedInstallDriver.step];try(intro;reflexivity);try discriminate.
 - destruct(Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames);[intro;reflexivity|discriminate].
 - destruct(Name_mem(cv_name cv)SourceTrustStage.reduceOpNames);[intro;reflexivity|discriminate].
Qed.
End SourceRecordInstall.
Print Assumptions SourceRecordInstall.none.
