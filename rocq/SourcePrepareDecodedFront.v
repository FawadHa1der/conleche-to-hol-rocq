(** Prelude selection consumes the same source positions before and after
    UTF-8 decoding, including the branch that uses a missing prelude record. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax AguaLFrontUtf8Declarations SourcePrepareFront SourceHoistDecodedMetadata SourceHoistDecodedIndex.
Import ListNotations AguaLFrontUtf8Declarations SourceHoistDecodedIndex.
Unset Implicit Arguments.
Module SourcePrepareDecodedFront.
Definition OptionRelated raw rich:=match raw,rich with
 |None,None=>True|Some before,Some after=>decodeDeclaration before=Some after|_,_=>False end.
Theorem pick raw rich:Related raw rich->forall name,
 OptionRelated(fst(SourcePrepareFront.pick name raw))(fst(SourcePrepareFront.pick name rich))/\
 Related(snd(SourcePrepareFront.pick name raw))(snd(SourcePrepareFront.pick name rich)).
Proof.
 intro Relation;induction Relation as[|before after rest tail Head Tail IH];intro name;cbn[SourcePrepareFront.pick fst snd].
 - split;[exact I|constructor].
 - rewrite(SourceHoistDecodedMetadata.declares _ _ Head name).
   destruct(SourcePrepareFront.declares name before);[exact(conj Head Tail)|].
   pose proof(IH name)as Rest.
   destruct(SourcePrepareFront.pick name rest)as[chosen remaining],(SourcePrepareFront.pick name tail)as[selected suffix].
   cbn[fst snd]in Rest|-*;destruct Rest as[Selected Remaining];split;[exact Selected|constructor;assumption].
Qed.
Theorem front pre decodedPre:Related pre decodedPre->forall raw rich,Related raw rich->
 Related(fst(SourcePrepareFront.front pre raw))(fst(SourcePrepareFront.front decodedPre rich))/\
 Related(snd(SourcePrepareFront.front pre raw))(snd(SourcePrepareFront.front decodedPre rich)).
Proof.
 intro Prelude;induction Prelude as[|before after rest tail Head Tail IH];intros raw rich Relation;cbn[SourcePrepareFront.front].
 - split;[constructor|exact Relation].
 - rewrite(SourceHoistDecodedMetadata.key _ _ Head).
   pose proof(pick raw rich Relation(SourcePrepareFront.key before))as Pick.
   destruct(SourcePrepareFront.pick(SourcePrepareFront.key before)raw)as[chosen remaining],
     (SourcePrepareFront.pick(SourcePrepareFront.key before)rich)as[selected suffix].
   cbn[fst snd]in Pick;destruct Pick as[Choice Remaining].
   pose proof(IH remaining suffix Remaining)as Later.
   destruct(SourcePrepareFront.front rest remaining)as[front endRaw],(SourcePrepareFront.front tail suffix)as[decoded endRich].
   cbn[fst snd]in Later|-*;destruct Later as[Front End];split;[constructor;[|exact Front]|exact End].
   destruct chosen as[value|],selected as[decodedValue|];cbn[OptionRelated]in Choice;try contradiction;assumption.
Qed.
End SourcePrepareDecodedFront.
Print Assumptions SourcePrepareDecodedFront.front.
