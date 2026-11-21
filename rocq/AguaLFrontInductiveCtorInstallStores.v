(** The original constructor tail performs exactly the two checked cardinality
    copies, retaining the scratch array across its permanent stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontInductivePermanentWords AguaLFrontInductiveCtorInstallCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontInductivePermanentWords AguaLFrontInductiveCtorInstallCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorInstallStores.
Definition indCtorTailWords m t:=[readWord m(tier0 70)(add t(W 5));readWord m(tier0 70)(add t(W 4))].
Local Opaque U W add ld64 set64 bound.
Theorem ind_ctor_stores p k s signal final:
 step p k indCtorTail s=Ok(signal,final)->
 signal=Returned[locals s 1]/\
 heap final=permanentWords(heap s)(locals s 1)5(indCtorTailWords(heap s)(locals s 0))/\
 locals final=locals s.
Proof.
 intro Run;unfold indCtorTail in Run;cbn[step evalArgs evalE evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 70)(add(locals s 0)(W 5)))as[params|error]eqn:Params;cbn[bind]in Run;[|discriminate].
 destruct(bound(add(locals s 1)(W 5))(words(heap s)(tier0 68)))eqn:First;cbn[bind heap locals setHeap]in Run;[|discriminate].
 destruct(ld64(set64(heap s)(tier0 68)(add(locals s 1)(W 5))params)(tier0 70)(add(locals s 0)(W 4)))as[fields|error]eqn:Fields;
 cbn[bind heap locals setHeap]in Run;[|discriminate].
 repeat match type of Run with context[if ?b then _ else _]=>destruct b eqn:?;cbn[bind heap locals setHeap step evalE evalArgs evalBin]in Run;try discriminate end.
 pose proof(front_id_ld64 _ _ _ _ Params)as P;pose proof(front_id_ld64 _ _ _ _ Fields)as F.
 rewrite read_word_set64_other in F by discriminate.
 injection Run as <- <-;unfold indCtorTailWords;rewrite P,F;repeat split;reflexivity.
Qed.
End AguaLFrontInductiveCtorInstallStores.
Print Assumptions AguaLFrontInductiveCtorInstallStores.ind_ctor_stores.
