(** Actual apply_rec acceptance removes the numeric sentinel and gives the
    exact source name arguments, including decoded source string bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontNatIds AguaLFrontApplyRecCode AguaLFrontApplyRecAccepted
 AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload AguaLFrontSourcePayloadNatural
 AguaLFrontSourceStringSpanDecoded AguaLFrontInputSlice Scan ScanTypes.
Import ListNotations X64Words AguaL AguaLFrontNatIds AguaLFrontApplyRecCode AguaLFrontApplyRecAccepted
 AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload AguaLFrontSourcePayloadNatural
 AguaLFrontSourceStringSpanDecoded AguaLFrontInputSlice ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceNameApplyArguments.
Definition NameApplication m name tag a b c:Prop:=match name with
 |NRStr pre text=>tag=W 1 /\ wordId a=pre /\
 Scan.unescape(frontRemaining m c b)=Some text /\ Scan.validUTF8 text=true
 |NRNum pre n=>tag=W 2 /\ wordId a=pre /\ wordId b=n end.
Theorem source_name_apply_arguments p fuel name strName numName levelName s m i record tag index a b c values final:
 LineOutputWords m(LRName i record)tag index a b c->
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus->
 lookup p name=Some(exactApplyRec strName numName levelName)->
 invoke p(exec p(Datatypes.S fuel))name[tag;index;a;b;c]s=Ok(values,final)->
 wordId index=i /\ NameApplication m record tag a b c.
Proof.
 destruct record as[pre text|pre n];cbn[LineOutputWords LinePayloadWords];
 intros[Index[Tag[Prefix Payload]]]Size Lookup Run;subst tag.
 - destruct(apply_rec_accepted_numeric p fuel name strName numName levelName s(W 1)index a b c values final
   Lookup ltac:(discriminate)ltac:(discriminate)Run)as[NI[NA NB]].
   split;[exact(Index NI)|];unfold NameApplication;split;[reflexivity|split;[exact(Prefix NA)|]].
   apply string_span_decoded;assumption.
 - destruct(apply_rec_accepted_numeric p fuel name strName numName levelName s(W 2)index a b c values final
   Lookup ltac:(discriminate)ltac:(discriminate)Run)as[NI[NA NB]].
   split;[exact(Index NI)|];unfold NameApplication;split;[reflexivity|split;[exact(Prefix NA)|]].
   apply Payload;apply NB;left;reflexivity.
Qed.
End AguaLFrontSourceNameApplyArguments.
Print Assumptions AguaLFrontSourceNameApplyArguments.source_name_apply_arguments.
