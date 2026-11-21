(** Full physical capability contents and ownership from the original body.
    The only entry premise is a real allocated fifteen-word DIND record. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentConstants AguaLFrontInductiveCapsCode.
Import ListNotations X64Words AguaL AguaLArenaMemory
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentConstants AguaLFrontInductiveCapsCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCapsLayout.
Definition CapsStored m base:=forall index,(index<15)%nat->
 readWord m(tier0 68)(permanentAddress base index)=if Nat.eqb index 7 then W 1 else W 0.
Local Opaque U W add exec.
Theorem ind_caps_execution p fuel name s base returned final:
 lookup p name=Some exactIndCaps->
 invoke p(exec p fuel)name[base]s=Ok(returned,final)->
 returned=[W 0]/\final=State(permanentWords(heap s)base 0 indCapsWords)(locals s).
Proof.
 intros Lookup Run;unfold invoke in Run;rewrite Lookup in Run;cbn[bind]in Run.
 destruct fuel as[|fuel];[discriminate|].
 change((r<-step p(exec p fuel)indCapsBody(State(heap s)(localsInit[base]));;
 let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)))=Ok(returned,final)) in Run.
 destruct(step p(exec p fuel)indCapsBody(State(heap s)(localsInit[base])))as[[signal after]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
 unfold indCapsBody in Body;apply permanent_constants_run in Body;cbn[step evalArgs evalE bind]in Body.
 injection Body as <- <-;injection Run as <- <-;split;reflexivity.
Qed.
Theorem ind_caps_layout p fuel name s base returned final:
 lookup p name=Some exactIndCaps->PermanentOwned(heap s)base(W 15)->
 invoke p(exec p fuel)name[base]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\
 PermanentPreserved(heap s)(heap final)base(W 15)/\CapsStored(heap final)base.
Proof.
 intros Lookup Owned Run;destruct(ind_caps_execution p fuel name s base returned final Lookup Run)as[-> ->].
 split;[reflexivity|split;[reflexivity|split]].
 - apply permanent_words_preserved;[exact Owned|change(0+15<=15);lia].
 - intros index Bound.
   assert(Value:nth_error indCapsWords index=Some(if Nat.eqb index 7 then W 1 else W 0)).
   { do 15(destruct index as[|index];[reflexivity|]);lia. }
   exact(permanent_words_value indCapsWords(heap s)base(W 15)0 index _ Owned ltac:(change(0+15<=15);lia)Value).
Qed.
End AguaLFrontInductiveCapsLayout.
Print Assumptions AguaLFrontInductiveCapsLayout.ind_caps_layout.
