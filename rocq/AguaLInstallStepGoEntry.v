(** Recover the actual reset and physical declaration loads from a successful
    invocation of the original installation dispatcher. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLStage.
From ConLeche Require Import AguaLInstallStepGoCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLInstallStepGoCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallStepGoEntry.
Local Opaque U W add mul ld64 exec invoke dispatch.
Local Transparent exec invoke.
Theorem execution p fuel name resetName pinName checkName valueName index accumulator s values final:
 lookup p name=Some(entryFunction resetName pinName checkName valueName)->
 invoke p(exec p fuel)name[index;accumulator]s=Ok(values,final)->
 exists k resetValues reset tag rawName signal last,
 fuel=Datatypes.S k/\
 invoke p(exec p k)resetName[](State(heap s)(localsInit[index;accumulator]))=Ok(resetValues,reset)/\
 ld64(heap reset)(tier0 67)(add(W 1)(mul(W 8)index))=Ok tag/\
 ld64(heap reset)(tier0 67)(add(W 2)(mul(W 8)index))=Ok rawName/\
 step p(exec p k)(dispatch pinName checkName valueName)
  (setLoc(setLoc(setLocs reset[6%nat]resetValues)2 tag)3(evalBin BAnd rawName(W 4294967295)))=Ok(signal,last)/\
 values=retVal signal/\final=State(heap last)(locals s).
Proof.
 intros Lookup Run;destruct fuel as[|fuel].
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[entryFunction body exec entryBody step evalArgs evalE bind locals localsInit nth heap]in Run.
   match type of Run with
   |context[invoke p ?interpreter resetName[]?start]=>
     change interpreter with(exec p fuel)in Run;
     destruct(invoke p(exec p fuel)resetName[]start)as[[resetValues reset]|error]eqn:Reset;
     cbn[bind]in Run;[|discriminate];
     pose proof(@invoke_locals p(exec p fuel)resetName _ start resetValues reset Reset)as ResetLocals
   end.
   cbn[setLocs setLoc locals heap hd tl Nat.eqb step evalE tagLoad nameLoad evalBin bind]in Run.
   rewrite ResetLocals in Run;cbn[locals localsInit nth heap evalBin bind]in Run.
   destruct(ld64(heap reset)(tier0 67)(add(W 1)(mul(W 8)index)))as[tag|error]eqn:Tag;
     cbn[bind]in Run;[|discriminate].
   cbn[setLoc locals heap Nat.eqb step evalE tagLoad nameLoad evalBin bind]in Run.
   rewrite ResetLocals in Run;cbn[locals localsInit nth heap evalBin bind]in Run.
   destruct(ld64(heap reset)(tier0 67)(add(W 2)(mul(W 8)index)))as[rawName|error]eqn:Name;
     cbn[bind]in Run;[|discriminate].
   match type of Run with
   |context[step p ?interpreter(dispatch pinName checkName valueName)?start]=>
     change interpreter with(exec p fuel)in Run;
     destruct(step p(exec p fuel)(dispatch pinName checkName valueName)start)
       as[[signal last]|error]eqn:Dispatch;cbn[bind]in Run;[|discriminate]
   end.
   injection Run as Values Final.
   exists fuel,resetValues,reset,tag,rawName,signal,last.
   repeat split;first[assumption|reflexivity|exact(eq_sym Values)|exact(eq_sym Final)].
Qed.
Local Opaque exec invoke.
End AguaLInstallStepGoEntry.
Print Assumptions AguaLInstallStepGoEntry.execution.
