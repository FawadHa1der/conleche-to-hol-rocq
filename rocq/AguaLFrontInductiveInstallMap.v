(** Pointwise results of the actual installation traversal reconstruct the exact
    ordered source map and the full physical declaration-pointer vector. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax ExportC X64Words AguaL AguaLArenaMemory AguaLFrontInductiveInstallInfo.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveInstallInfo.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallMap.
Definition PermanentInfoVector levels m lower base infos:=forall index info,nth_error infos index=Some info->
 exists q,readWord m(tier0 68)(add base(W(Z.of_nat index)))=q/\PermanentIndInfo levels m lower q info.
Theorem source_map_from_entries (A:Type)(source:A->ExportC.Result ConstantInfo) records:
 forall(R:nat->ConstantInfo->Prop),
 (forall index record,nth_error records index=Some record->exists info,source record=inr info/\R index info)->
 exists infos,ExportC.mapM source records=inr infos/\List.length infos=List.length records/\
 (forall index info,nth_error infos index=Some info->R index info).
Proof.
 induction records as[|record records IH];intros R Entries.
 - exists [];split;[reflexivity|split;[reflexivity|intros index info Found;destruct index;discriminate]].
 - destruct(Entries 0%nat record eq_refl)as(info&Head&HeadR).
   destruct(IH(fun index=>R(Datatypes.S index))ltac:(intros index item Found;exact(Entries(Datatypes.S index)item Found)))as(infos&Map&Length&Reading).
   exists(info::infos);split.
   + cbn[ExportC.mapM];rewrite Head;cbn[ExportC.bind];rewrite Map;reflexivity.
   + split;[cbn[List.length];rewrite Length;reflexivity|].
     intros index item Found;destruct index as[|index];cbn[nth_error]in Found.
     * injection Found as Same;subst item;exact HeadR.
     * exact(Reading index item Found).
Qed.
Theorem installed_source_vector (A:Type)(source:A->ExportC.Result ConstantInfo) records levels m lower base:
 (forall index,(index<List.length records)%nat->exists q info,
   (exists record,nth_error records index=Some record/\source record=inr info)/\
   readWord m(tier0 68)(add base(W(Z.of_nat index)))=q/\PermanentIndInfo levels m lower q info)->
 exists infos,ExportC.mapM source records=inr infos/\List.length infos=List.length records/\PermanentInfoVector levels m lower base infos.
Proof.
 intro Entries;apply(source_map_from_entries A source records(fun index info=>exists q,
 readWord m(tier0 68)(add base(W(Z.of_nat index)))=q/\PermanentIndInfo levels m lower q info)).
 intros index record Found.
 assert(Bound:(index<List.length records)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
 destruct(Entries index Bound)as(q&info&(actual&Actual&Source)&Read&Meaning).
 rewrite Found in Actual;injection Actual as Same;subst actual.
 exists info;split;[exact Source|exists q;split;assumption].
Qed.
End AguaLFrontInductiveInstallMap.
Print Assumptions AguaLFrontInductiveInstallMap.installed_source_vector.
