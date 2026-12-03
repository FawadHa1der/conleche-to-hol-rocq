(** Source-only draft: successful actual erec_ci execution supplies all
    three nested calls and their fuel. These calls are conclusions, not
    caller-supplied callee-correctness premises. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLStage.
From ConLeche Require Import AguaLErecCiCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLErecCiCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecCiEntry.
Local Opaque U W add mul ld64 ciWrites.
Theorem execution p fuel name allocName copyName index kind s values final :
 lookup p name=Some(ciFunction allocName copyName)->
 invoke p(exec p fuel)name[index;kind]s=Ok(values,final)->
 exists k lo amount allocation first copied second record third signal last,
 fuel=Datatypes.S k/\
 ld64(heap s)(tier0 67)(add(W 3)(mul(W 8)index))=Ok lo/\
 ld64(heap s)(tier0 67)(add(W 4)(mul(W 8)index))=Ok amount/\
 invoke p(exec p k)allocName[amount](ciEntry s index kind lo amount)=Ok(allocation,first)/\
 invoke p(exec p k)copyName[hd(W 0)allocation;add(W 1)lo;amount]
  (setLocs first[4%nat]allocation)=Ok(copied,second)/\
 invoke p(exec p k)allocName[W 8](setLocs second[5%nat]copied)=Ok(record,third)/\
 step p(exec p k)ciWrites(setLocs third[6%nat]record)=Ok(signal,last)/\
 values=retVal signal/\final=State(heap last)(locals s).
Proof.
 intros Lookup Run;destruct fuel as[|fuel].
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[ciFunction body exec ciBody step evalArgs evalE ciLoad declAddress evalBin
    bind locals localsInit nth heap]in Run.
   destruct(ld64(heap s)(tier0 67)(add(W 3)(mul(W 8)index)))as[lo|error]eqn:Lo;
    cbn[bind setLoc locals localsInit nth heap Nat.eqb step evalE ciLoad declAddress evalBin]in Run;[|discriminate].
   destruct(ld64(heap s)(tier0 67)(add(W 4)(mul(W 8)index)))as[amount|error]eqn:Amount;
    cbn[bind setLoc locals localsInit nth heap Nat.eqb step evalE evalArgs evalBin]in Run;[|discriminate].
   match type of Run with
   |context[invoke p ?interpreter allocName[amount]?start]=>
    change interpreter with(exec p fuel)in Run;
    destruct(invoke p(exec p fuel)allocName[amount]start)as[[allocation first]|error]eqn:Allocate;
    cbn[bind]in Run;[|discriminate];
    pose proof(@invoke_locals p(exec p fuel)allocName _ start allocation first Allocate)as FirstLocals
   end.
   cbn[setLocs setLoc locals heap hd tl Nat.eqb step evalE evalArgs evalBin bind]in Run.
   rewrite FirstLocals in Run;cbn[setLoc locals localsInit nth heap Nat.eqb evalBin bind]in Run.
   match type of Run with
   |context[invoke p ?interpreter copyName ?arguments ?start]=>
    change interpreter with(exec p fuel)in Run;
    destruct(invoke p(exec p fuel)copyName arguments start)as[[copied second]|error]eqn:Copy;
    cbn[bind]in Run;[|discriminate]
   end.
   cbn[step evalE evalArgs bind]in Run.
   match type of Run with
   |context[invoke p ?interpreter allocName[W 8]?start]=>
    change interpreter with(exec p fuel)in Run;
    destruct(invoke p(exec p fuel)allocName[W 8]start)as[[record third]|error]eqn:Record;
    cbn[bind]in Run;[|discriminate]
   end.
   match type of Run with
   |context[step p ?interpreter ciWrites ?start]=>
    change interpreter with(exec p fuel)in Run;
    destruct(step p(exec p fuel)ciWrites start)as[[signal last]|error]eqn:Writes;
    cbn[bind]in Run;[|discriminate]
   end.
   injection Run as Values Final.
   exists fuel,lo,amount,allocation,first,copied,second,record,third,signal,last.
   repeat split;first[assumption|reflexivity|exact(eq_sym Values)|exact(eq_sym Final)].
Qed.
End AguaLErecCiEntry.
Print Assumptions AguaLErecCiEntry.execution.
