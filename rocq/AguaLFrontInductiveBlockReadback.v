(** The exact six returned physical words identify all three complete typed
    vectors and their source list cardinalities, ready for validation/install. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontInductiveBlockStored
 AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector.
Import ListNotations X64Words AguaL AguaLArenaMemory ScanTypes AguaLFrontInductiveBlockStored
 AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveBlockReadback.
Definition TypedBlockArguments m returned types ctors recs:=exists typeBase ctorBase recBase,
 returned=[typeBase;W(Z.of_nat(length types));ctorBase;W(Z.of_nat(length ctors));recBase;W(Z.of_nat(length recs))]/\
 TypeVector m typeBase types/\CtorVector m ctorBase ctors/\RecVector m recBase recs/\
 Z.of_nat(length types)<wordModulus/\Z.of_nat(length ctors)<wordModulus/\Z.of_nat(length recs)<wordModulus.
Theorem block_metadata_readback m base types ctors recs:BlockStored m base(ctors,recs,types)->
 TypedBlockArguments m
 [readWord m(tier0 70)(add base(W 0));readWord m(tier0 70)(add base(W 1));
 readWord m(tier0 70)(add base(W 2));readWord m(tier0 70)(add base(W 3));
 readWord m(tier0 70)(add base(W 4));readWord m(tier0 70)(add base(W 5))]types ctors recs.
Proof.
 intro Stored.
 destruct(Stored 4%nat ltac:(repeat constructor))as[tp[TP[TC[TV[TB[TS TSpan]]]]]].
 destruct(Stored 1%nat ltac:(repeat constructor))as[cp[CP[CC[CV[CB[CS CSpan]]]]]].
 destruct(Stored 3%nat ltac:(repeat constructor))as[rp[RP[RC[RV[RB[RS RSpan]]]]]].
 exists tp,cp,rp;split.
 - change(readWord m(tier0 70)(add base(W 0))=tp)in TP.
   change(readWord m(tier0 70)(add base(W 1))=W(Z.of_nat(length types)))in TC.
   change(readWord m(tier0 70)(add base(W 2))=cp)in CP.
   change(readWord m(tier0 70)(add base(W 3))=W(Z.of_nat(length ctors)))in CC.
   change(readWord m(tier0 70)(add base(W 4))=rp)in RP.
   change(readWord m(tier0 70)(add base(W 5))=W(Z.of_nat(length recs)))in RC.
   rewrite TP,TC,CP,CC,RP,RC;reflexivity.
 - exact(conj TV(conj CV(conj RV(conj TB(conj CB RB))))).
Qed.
End AguaLFrontInductiveBlockReadback.
Print Assumptions AguaLFrontInductiveBlockReadback.block_metadata_readback.
