(** The successful physical escape-tail output trace is exactly the
    source unescape prefix, with the same residual cursor and input bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowthFrame AguaLFrontInputSlice
  AguaLFrontUtf8Model AguaLFrontUtf8Growth AguaLFrontEscapeModel AguaLFrontEscapeCursor
  AguaLFrontOutputTrace AguaLFrontOutputNaturals AguaLFrontSourceUtf8 AguaLFrontSourceEscapeStep Scan.
Import ListNotations X64Words AguaL AguaLArenaGrowthFrame AguaLFrontInputSlice
  AguaLFrontUtf8Model AguaLFrontUtf8Growth AguaLFrontEscapeModel AguaLFrontEscapeCursor
  AguaLFrontOutputTrace AguaLFrontOutputNaturals AguaLFrontSourceUtf8 AguaLFrontSourceEscapeStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceTailOutput.
Local Opaque word byte U W add sub eqb escapeOneModel utf8PutModel utf8Words.
Lemma source_utf8_naturals cp : U cp<1114112 ->
  outputNaturals(utf8Words cp)=Scan.utf8Of(Z.to_nat(U cp)).
Proof.
  intro Bound;unfold outputNaturals;rewrite <-(map_map U Z.to_nat(utf8Words cp)),front_utf8_source by exact Bound.
  rewrite map_map;transitivity(map(fun n:nat=>n)(Scan.utf8Of(Z.to_nat(U cp))));
    [apply map_ext;intro n;apply Nat2Z.id|apply map_id].
Qed.
Theorem source_tail_output m top ending index count cursor :
  (U index<U ending -> exists rest,frontRemaining m ending index=92%nat::rest) ->
  escapeTailModel m top ending index count=Some cursor ->
  exists emitted,escapeTailOutput m ending index=Some emitted /\
    Scan.unescape(frontRemaining m ending index)=
      option_map(app(outputNaturals emitted))
        (Scan.unescape(frontRemaining(escapeMemory cursor)ending(escapeIndex cursor))).
Proof.
  intros Slash;unfold escapeTailModel,escapeTailOutput;destruct(U index<?U ending)eqn:Before.
  - destruct(escapeOneModel m ending index)as[|ok[|cp[|next rest]]]eqn:Decode;try discriminate.
    destruct rest;try discriminate;destruct(eqb ok(W 0))eqn:Valid;[discriminate|].
    destruct(utf8PutModel m top count cp)as[[advanced final]|]eqn:Write;[|discriminate].
    destruct(U next<=?U index);[discriminate|].
    intro Run;injection Run as C;subst cursor;cbn[escapeMemory escapeIndex].
    apply Z.ltb_lt in Before;destruct(Slash Before)as[tail Head].
    destruct(physical_unescape_step m ending index ok cp next tail Head Decode Valid)as[Bound Source].
    exists(utf8Words cp);split;[reflexivity|rewrite source_utf8_naturals by exact Bound].
    rewrite(front_remaining_bytes final m ending next(growth_bytes _ _ _(utf8_put_growth _ _ _ _ _ _ Write)243));exact Source.
  - intro Run;injection Run as C;subst cursor;exists[];split;[reflexivity|].
    cbn[escapeMemory escapeIndex outputNaturals map];destruct(Scan.unescape(frontRemaining m ending index));reflexivity.
Qed.
Print Assumptions source_tail_output.
End AguaLFrontSourceTailOutput.
