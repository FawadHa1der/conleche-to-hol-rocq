(** Complete installed block pointers derive every ordered type/RHS key
    group and raw expression readback, with the decoded source references. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontDeclRowMeaning
 AguaLFrontInductiveInstallInfo AguaLFrontInductiveInstallMap SourceUsedConstantsSequence SourceUsedConstantsDeclarations
 AguaLHoistBlockCode AguaLHoistBlockKeys AguaLHoistInfoKeys.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDeclRowMeaning
 AguaLFrontInductiveInstallInfo AguaLFrontInductiveInstallMap SourceUsedConstantsSequence SourceUsedConstantsDeclarations
 AguaLHoistBlockCode AguaLHoistBlockKeys.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBlockReadback.
Theorem suffix levels m lower base infos:
 forall position cursor,U cursor=Z.of_nat position->Z.of_nat(position+List.length infos)<wordModulus->
 (forall offset info,nth_error infos offset=Some info->
 exists pointer,readWord m(tier0 68)(add base(W(Z.of_nat(position+offset))))=pointer/\PermanentIndInfo levels m lower pointer info)->
 exists groups expressions,BlockKeys m base cursor groups/\List.length groups=List.length infos/\
 Forall2(Forall2(FullExpressionReadback levels m))groups expressions/\
 Forall2(fun expressions info=>referencesMany expressions=referencesMany(infoExpressions info))expressions infos.
Proof.
 induction infos as[|info rest IH];intros position cursor Cursor Bound Rows.
 - exists[],[];repeat split;constructor.
 - destruct(Rows 0%nat info eq_refl)as[pointer[Pointer Meaning]];rewrite Nat.add_0_r in Pointer.
   assert(CursorWord:W(Z.of_nat position)=cursor)by(rewrite <-Cursor;apply W_U).
   rewrite CursorWord in Pointer.
   destruct(AguaLHoistInfoKeys.source levels m lower pointer info Meaning)as[keys[expressions[Keys[Reads References]]]].
   assert(Next:U(add cursor(W 1))=Z.of_nat(Datatypes.S position)).
   { rewrite add_unsigned;change(U(W 1))with 1;rewrite Cursor,Nat2Z.inj_succ;apply Z.mod_small;cbn[List.length]in Bound;rewrite Nat2Z.inj_add,Nat2Z.inj_succ in Bound;lia. }
   assert(NextBound:Z.of_nat(Datatypes.S position+List.length rest)<wordModulus).
   { replace(Datatypes.S position+List.length rest)%nat with(position+List.length(info::rest))%nat by(cbv[List.length];lia);exact Bound. }
   assert(Tail:forall offset next,nth_error rest offset=Some next->
    exists pointer,readWord m(tier0 68)(add base(W(Z.of_nat(Datatypes.S position+offset))))=pointer/\PermanentIndInfo levels m lower pointer next).
   { intros offset next Found;replace(Datatypes.S position+offset)%nat with(position+Datatypes.S offset)%nat by lia;apply(Rows(Datatypes.S offset)next Found). }
   destruct(IH(Datatypes.S position)(add cursor(W 1))Next NextBound Tail)
   as[groups[expressionGroups[Remaining[Length[Readbacks RefGroups]]]]].
   exists(keys::groups),(expressions::expressionGroups);split.
   + split;[unfold blockPointer;rewrite Pointer;exact Keys|exact Remaining].
   + split;[cbn[List.length];rewrite Length;reflexivity|split;constructor;assumption].
Qed.
Theorem vector levels m lower base infos:
 PermanentInfoVector levels m lower base infos->Z.of_nat(List.length infos)<wordModulus->
 exists groups expressions,BlockKeys m base(W 0)groups/\List.length groups=List.length infos/\
 Forall2(Forall2(FullExpressionReadback levels m))groups expressions/\
 Forall2(fun expressions info=>referencesMany expressions=referencesMany(infoExpressions info))expressions infos.
Proof.
 intros Vector Bound;apply(suffix levels m lower base infos 0%nat(W 0));[reflexivity|exact Bound|exact Vector].
Qed.
End AguaLHoistBlockReadback.
Print Assumptions AguaLHoistBlockReadback.vector.
