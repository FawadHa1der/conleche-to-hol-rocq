(** The four original recursor tail stores retain their exact checked loads
    and word-addition order. Parser bounds are applied separately. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontInductivePermanentWords AguaLFrontInductiveRecPermanentInputs AguaLFrontInductiveRecInstallCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontInductivePermanentWords AguaLFrontInductiveRecPermanentInputs AguaLFrontInductiveRecInstallCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecInstallStores.
Definition indRecTailWords m t lo count:=[recMajorWord m t;recMinorWord m t;lo;count].
Local Opaque U W add ld64 set64 bound.
Theorem ind_rec_stores p k s signal final:
 step p k indRecTail s=Ok(signal,final)->
 signal=Returned[locals s 1]/\
 heap final=permanentWords(heap s)(locals s 1)5(indRecTailWords(heap s)(locals s 0)(locals s 3)(locals s 4))/\
 locals final=locals(setLoc s 5(recMinorWord(heap s)(locals s 0))).
Proof.
 intro Run;unfold indRecTail in Run;cbn[step evalArgs evalE evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 70)(add(locals s 0)(W 8)))as[params|error]eqn:Params;cbn[bind]in Run;[|discriminate].
 destruct(ld64(heap s)(tier0 70)(add(locals s 0)(W 7)))as[motives|error]eqn:Motives;cbn[bind]in Run;[|discriminate].
 destruct(ld64(heap s)(tier0 70)(add(locals s 0)(W 6)))as[minors|error]eqn:Minors;
 cbn[bind heap locals setLoc setHeap Nat.eqb]in Run;[|discriminate].
 destruct(ld64(heap s)(tier0 70)(add(locals s 0)(W 5)))as[indices|error]eqn:Indices;
 cbn[bind heap locals setLoc setHeap Nat.eqb]in Run;[|discriminate].
 repeat match type of Run with context[if ?b then _ else _]=>destruct b eqn:?;cbn[bind heap locals setLoc setHeap Nat.eqb evalE evalBin evalArgs step]in Run;try discriminate end.
 pose proof(front_id_ld64 _ _ _ _ Params)as P;pose proof(front_id_ld64 _ _ _ _ Motives)as M.
 pose proof(front_id_ld64 _ _ _ _ Minors)as N;pose proof(front_id_ld64 _ _ _ _ Indices)as I.
 injection Run as <- <-;unfold indRecTailWords,recMajorWord,recMinorWord;rewrite P,M,N,I;repeat split;reflexivity.
Qed.
End AguaLFrontInductiveRecInstallStores.
Print Assumptions AguaLFrontInductiveRecInstallStores.ind_rec_stores.
