(** Every actual per-record call is joined to its pointer write and recursive
    traversal. Previously installed complete meanings and pointer cells survive
    all subsequent iterations, with no recursive-call correctness premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLStage AguaLFirstCallAccepted AguaLWordStoreFrame AguaLFrontParamPutRoom
 AguaLFrontInductiveInstallCode AguaLFrontInductiveInstallCalls AguaLFrontInductiveInstallRange
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentAppend AguaLFrontInductiveCtorCheckArithmetic
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentExtension.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLStage AguaLFirstCallAccepted AguaLWordStoreFrame AguaLFrontParamPutRoom
 AguaLFrontInductiveInstallCode AguaLFrontInductiveInstallCalls AguaLFrontInductiveInstallRange
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentAppend AguaLFrontInductiveCtorCheckArithmetic
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentExtension.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallLoopSemantics.
Section Loop.
Variable p:program.
Variable fn helper:string.
Variable pointer:expr.
Hypothesis Lookup:lookup p fn=Some(FunDecl 4 6(installVectorBody fn helper pointer)).
Variable source:word.
Variable count:nat.
Variable Invariant:mem->Prop.
Hypothesis Framed:forall m final,WordStoreFrame[68]%nat m final->Invariant m->Invariant final.
Variable ValueType:Type.
Variable SourceResult:nat->ValueType->Prop.
Variable Meaning:mem->Z->word->ValueType->Prop.
Hypothesis MeaningFramed:forall m final destination size lower q value,
 Invariant m->Invariant final->PermanentExtension m final destination size->U destination+U size<=lower->
 Meaning m lower q value->Meaning final lower q value.
Hypothesis Element:forall fuel s input values after index lower,
 Invariant(heap s)->ParamReady(heap s)->locals s 1=source->locals s 3=W(Z.of_nat index)->(index<count)%nat->
 lower<=U(readWord(heap s)(tier0 68)(W 0))+1->
 evalE pointer s=Ok input->invoke p(exec p fuel)helper[input]s=Ok(values,after)->
 exists q value,values=[q]/\SourceResult index value/\Meaning(heap after)lower q value/\PermanentAppended(heap s)(heap after).
Definition InstalledSuffix m destination lower start:=forall index,(start<=index<count)%nat->
 exists q value,SourceResult index value/\readWord m(tier0 68)(add destination(W(Z.of_nat index)))=q/\
 Meaning m lower q value.
Local Opaque exec invoke U W add installVectorBody.
Theorem install_vector_semantics fuel s destination lower index returned final:
 Z.of_nat count<wordModulus->(index<=count)%nat->Invariant(heap s)->PermanentOwned(heap s)destination(W(Z.of_nat count))->
 U destination+U(W(Z.of_nat count))<=lower<=U(readWord(heap s)(tier0 68)(W 0))+1->
 invoke p(exec p fuel)fn[destination;source;W(Z.of_nat count);W(Z.of_nat index)]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\Invariant(heap final)/\InstallRangeFrame(heap s)(heap final)destination(W(Z.of_nat count))index/\InstalledSuffix(heap final)destination lower index.
Proof.
 revert s destination lower index returned final;induction fuel as[|fuel IH];intros s destination lower index returned final CountBound Index Inv Owned Lower Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
   apply invoke_body with(fd:=FunDecl 4 6(installVectorBody fn helper pointer))in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   rewrite exec_unroll in Body;change(body(FunDecl 4 6(installVectorBody fn helper pointer)))with(installVectorBody fn helper pointer)in Body.
   set(initial:=AguaL.State(heap s)(localsInit[destination;source;W(Z.of_nat count);W(Z.of_nat index)]))in *.
   assert(IndexWord:U(W(Z.of_nat index))=Z.of_nat index)by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
   assert(CountWord:U(W(Z.of_nat count))=Z.of_nat count)by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
   destruct(Nat.lt_ge_cases index count)as[Active|Stopped].
   + assert(Less:U(locals initial 3)<U(locals initial 2)).
     { change(U(W(Z.of_nat index))<U(W(Z.of_nat count)));rewrite IndexWord,CountWord;lia. }
     pose proof(install_vector_active p(exec p fuel)fn helper pointer initial signal last Less Body)as ActiveRun.
     destruct(install_vector_element p(exec p fuel)fn helper pointer initial signal last ActiveRun)as[input[values[loaded[Input[Call Store]]]]].
     destruct(Element fuel initial input values loaded index lower Inv(proj1 Owned)eq_refl eq_refl Active(proj2 Lower)Input Call)
       as(q&value&Values&Source&ValueMeaning&Appended).
     pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as LoadedLocals.
     pose proof(Framed _ _(permanent_appended_frame _ _ Appended)Inv)as LoadedInv.
     pose proof(permanent_appended_owned _ _ _ _ Appended Owned)as LoadedOwned.
     set(installed:=setLocs loaded[4%nat]values)in *.
     destruct(install_vector_write p(exec p fuel)fn installed signal last Store)as[Write Next].
     set(written:=setHeap installed(set64(heap installed)(tier0 68)(add(locals installed 0)(locals installed 3))(locals installed 4)))in *.
     assert(HeapWritten:heap written=set64(heap loaded)(tier0 68)(add destination(W(Z.of_nat index)))(hd(W 0)values)).
     { unfold written,installed;cbn[setHeap setLocs setLoc heap locals hd tl Nat.eqb];rewrite LoadedLocals;reflexivity. }
     assert(HeapInstalled:heap installed=heap loaded)by reflexivity.
     assert(WrittenInv:Invariant(heap written)).
     { rewrite HeapWritten;eapply Framed;[apply word_store_write;left;reflexivity|exact LoadedInv]. }
     assert(Offset:Z.of_nat index<U(W(Z.of_nat count)))by(rewrite CountWord;lia).
     destruct(install_range_write(heap loaded)destination(W(Z.of_nat count))index(hd(W 0)values)LoadedOwned Offset)as[WrittenFrame Value].
     rewrite <-HeapWritten in WrittenFrame.
     destruct(install_vector_next p(exec p fuel)fn written signal last Next)as[nextValues[after[CallNext[Signal Last]]]].
     assert(Args:[locals written 0;locals written 1;locals written 2;add(locals written 3)(W 1)]=
       [destination;source;W(Z.of_nat count);W(Z.of_nat(Datatypes.S index))]).
     { unfold written,installed;cbn[setHeap setLocs setLoc heap locals hd tl Nat.eqb];rewrite LoadedLocals;cbn[initial locals localsInit nth].
       change(W 1)with(W(Z.of_nat 1));rewrite natural_words_add;replace(index+1)%nat with(Datatypes.S index)by lia;reflexivity. }
     rewrite Args in CallNext.
     destruct(IH written destination lower(Datatypes.S index)nextValues after CountBound ltac:(lia)WrittenInv(install_range_owned _ _ _ _ _ WrittenFrame)ltac:(split;[exact(proj1 Lower)|pose proof(install_range_growth _ _ _ _ _ WrittenFrame);pose proof(permanent_appended_growth _ _ Appended);cbn[initial heap]in *;lia])CallNext)
       as[NextReturned[AfterLocals[AfterInv[AfterFrame AfterSuffix]]]].
     assert(Frame:InstallRangeFrame(heap s)(heap after)destination(W(Z.of_nat count))index).
     { eapply install_range_trans;[apply install_range_appended;[exact Owned|exact Appended]|].
       eapply install_range_trans;[exact WrittenFrame|exact(install_range_weaken _ _ _ _ index(Datatypes.S index)ltac:(lia)AfterFrame)]. }
     assert(WrittenValue:readWord(heap written)(tier0 68)(add destination(W(Z.of_nat index)))=q).
     { rewrite HeapWritten;rewrite Value;rewrite Values;reflexivity. }
     assert(ValueRetained:readWord(heap after)(tier0 68)(add destination(W(Z.of_nat index)))=q).
     { rewrite(install_range_prefix _ _ _ _ _ AfterFrame);[exact WrittenValue| |left].
       - destruct(work_block_address (heap written)68 destination(W(Z.of_nat count))(W(Z.of_nat index))
           (proj1(install_range_owned _ _ _ _ _ WrittenFrame))(proj2(install_range_owned _ _ _ _ _ WrittenFrame))ltac:(rewrite IndexWord,CountWord;lia))as[Address[Inside Bounds]];exact Inside.
       - rewrite(proj1(work_block_address (heap written)68 destination(W(Z.of_nat count))(W(Z.of_nat index))
           (proj1(install_range_owned _ _ _ _ _ WrittenFrame))(proj2(install_range_owned _ _ _ _ _ WrittenFrame))ltac:(rewrite IndexWord,CountWord;lia))),IndexWord;lia. }
     assert(FinalMeaning:Meaning(heap after)lower q value).
     { eapply MeaningFramed;[exact LoadedInv|exact AfterInv| |exact(proj1 Lower)|exact ValueMeaning].
       apply install_range_extension with(start:=index).
       eapply install_range_trans;[exact WrittenFrame|exact(install_range_weaken _ _ _ _ index(Datatypes.S index)ltac:(lia)AfterFrame)]. }
     assert(Suffix:InstalledSuffix(heap after)destination lower index).
     { intros position[Start End];destruct(Nat.eq_dec position index)as[Same|Later].
       - subst position;exists q,value;split;[exact Source|split;assumption].
       - exact(AfterSuffix position ltac:(lia)). }
     subst signal last final;cbn[retVal setLocs setLoc heap]in Returned|-*.
     split;[exact Returned|split;[exact Locals|split;[exact AfterInv|split;[exact Frame|exact Suffix]]]].
   + assert(Enough:U(locals initial 2)<=U(locals initial 3)).
     { change(U(W(Z.of_nat count))<=U(W(Z.of_nat index)));rewrite IndexWord,CountWord;lia. }
     destruct(install_vector_stopped p(exec p fuel)fn helper pointer initial signal last Enough Body)as[Signal Last].
     subst signal last final;cbn[retVal initial heap]in Returned|-*.
     split;[exact Returned|split;[exact Locals|split;[exact Inv|split;[apply install_range_refl;exact Owned|]]]]. intros position Bounds;exfalso;lia.
Qed.
End Loop.
End AguaLFrontInductiveInstallLoopSemantics.
Print Assumptions AguaLFrontInductiveInstallLoopSemantics.install_vector_semantics.
