(** Accepted original recursor metadata guards establish the exact source
    parameter/motive/minor counts and optional K flag, then execute the tail. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontInductiveRecStored AguaLFrontInductiveCtorCheckArithmetic AguaLFrontInductiveRecCheckCode.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontInductiveRecStored AguaLFrontInductiveCtorCheckArithmetic AguaLFrontInductiveRecCheckCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecChecks.
Local Opaque U W add sub eqb ld64.
Theorem rec_checks p k tail s pointer record params nTypes nCtors expected signal final:
 RecStored(heap s)pointer record->locals s 0=pointer->locals s 1=W(Z.of_nat params)->
 locals s 2=W(Z.of_nat nTypes)->locals s 3=W(Z.of_nat nCtors)->locals s 4=recKWord expected->
 Z.of_nat params<wordModulus->Z.of_nat nTypes<wordModulus->Z.of_nat nCtors<wordModulus->
 step p k(viRecChecks tail)s=Ok(signal,final)->
 recNumParams record=params/\recNumMotives record=nTypes/\recNumMinors record=nCtors/\
 (match expected with None=>True|Some flag=>recK record=flag end)/\step p k tail s=Ok(signal,final).
Proof.
 intros Stored Pointer ParamsWord TypesWord CtorsWord KWord ParamsBound TypesBound CtorsBound Run.
 pose proof(Stored 8%nat ltac:(lia))as[ParamsCell ParamsFit].
 pose proof(Stored 7%nat ltac:(lia))as[TypesCell TypesFit].
 pose proof(Stored 6%nat ltac:(lia))as[CtorsCell CtorsFit].
 pose proof(Stored 2%nat ltac:(lia))as KCell.
 cbn[RecFieldStored recFieldValue recFieldOffset]in ParamsCell,ParamsFit,TypesCell,TypesFit,CtorsCell,CtorsFit,KCell.
 change(readWord(heap s)(tier0 70)(add pointer(W 8))=W(Z.of_nat(recNumParams record)))in ParamsCell.
 change(readWord(heap s)(tier0 70)(add pointer(W 7))=W(Z.of_nat(recNumMotives record)))in TypesCell.
 change(readWord(heap s)(tier0 70)(add pointer(W 6))=W(Z.of_nat(recNumMinors record)))in CtorsCell.
 change(readWord(heap s)(tier0 70)(add pointer(W 4))=(if recK record then W 1 else W 0))in KCell.
 unfold viRecChecks in Run;cbn[step evalC evalCmp evalE evalBin bind]in Run.
 rewrite Pointer,ParamsWord in Run.
 destruct(ld64(heap s)(tier0 70)(add pointer(W 8)))as[paramWord|error]eqn:ParamRead;cbn[negb bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ ParamRead)as P;rewrite ParamsCell in P;subst paramWord.
 destruct(eqb(W(Z.of_nat(recNumParams record)))(W(Z.of_nat params)))eqn:Params;cbn[negb bind]in Run;[|discriminate].
 apply eqb_spec in Params;apply(natural_words_equal _ _ ParamsFit ParamsBound)in Params.
 rewrite Pointer,TypesWord in Run.
 destruct(ld64(heap s)(tier0 70)(add pointer(W 7)))as[typeWord|error]eqn:TypeRead;cbn[negb bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ TypeRead)as T;rewrite TypesCell in T;subst typeWord.
 destruct(eqb(W(Z.of_nat(recNumMotives record)))(W(Z.of_nat nTypes)))eqn:Types;cbn[negb bind]in Run;[|discriminate].
 apply eqb_spec in Types;apply(natural_words_equal _ _ TypesFit TypesBound)in Types.
 rewrite Pointer,CtorsWord in Run.
 destruct(ld64(heap s)(tier0 70)(add pointer(W 6)))as[ctorWord|error]eqn:CtorRead;cbn[negb bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ CtorRead)as C;rewrite CtorsCell in C;subst ctorWord.
 destruct(eqb(W(Z.of_nat(recNumMinors record)))(W(Z.of_nat nCtors)))eqn:Ctors;cbn[negb bind]in Run;[|discriminate].
 apply eqb_spec in Ctors;apply(natural_words_equal _ _ CtorsFit CtorsBound)in Ctors.
 rewrite KWord in Run.
 split;[exact Params|split;[exact Types|split;[exact Ctors|]]].
 destruct expected as[flag|];cbn[recKWord]in Run.
 - destruct flag;[change(eqb(W 2)(W 0))with false in Run|change(eqb(W 1)(W 0))with false in Run];cbn[negb bind]in Run.
   all:rewrite Pointer in Run.
   all:destruct(ld64(heap s)(tier0 70)(add pointer(W 4)))as[kWord|error]eqn:KRead;cbn[negb bind]in Run;[|discriminate].
   all:pose proof(front_id_ld64 _ _ _ _ KRead)as K;rewrite KCell in K;subst kWord.
   all:destruct(recK record)eqn:Actual;change(sub(W 2)(W 1))with(W 1)in Run||change(sub(W 1)(W 1))with(W 0)in Run.
   all:try(rewrite X64Words.eqb_refl in Run);try(change(eqb(W 0)(W 1))with false in Run);try(change(eqb(W 1)(W 0))with false in Run);cbn[negb bind]in Run;try discriminate;split;auto.
 - rewrite X64Words.eqb_refl in Run;cbn[negb bind]in Run;split;[exact I|exact Run].
Qed.
End AguaLFrontInductiveRecChecks.
Print Assumptions AguaLFrontInductiveRecChecks.rec_checks.
