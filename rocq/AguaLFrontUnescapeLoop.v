(** Finite execution of the complete actual validating loop. Recursive
    fuel and each nested UTF8 validation result remain explicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeIteration.
Import ListNotations X64Words AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUnescapeLoop.
Local Opaque word byte U W len8 unescapeIteration unescapeIterationModel.
Theorem unescape_loop p classes validName byteName valueName hexName nextName :
  Utf8ValidContract p classes validName ->
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hexName=Some(exactFrontHex4 byteName valueName) -> UNextContract p nextName ->
  forall fuel s signal final,
  exec p fuel(unescapeLoop validName byteName hexName nextName)s=Ok(signal,final) ->
  exists result,unescapeLoopModel fuel(heap s)classes(locals s 0)(locals s 2)(locals s 1)=Some result /\
    heap final=heap s /\ locals final 1=locals s 1 /\
    match result with UnescapeRejected=>signal=Returned[W 0]
    |UnescapeEnd index start=>signal=Normal /\ locals final 0=index /\ locals final 2=start end.
Proof.
  intros Valid Bytes Hex Name Next fuel;induction fuel as[|fuel IH];intros s signal final Run;[discriminate|].
  cbn[exec unescapeLoop unescapeGuard step evalC evalE evalCmp bind]in Run;cbn[unescapeLoopModel].
  destruct(U(locals s 0)<?U(len8(heap s)243));cbn[andb bind]in Run|-*.
  2:{ injection Run as Signal State;subst signal final;exists(UnescapeEnd(locals s 0)(locals s 2));repeat split;reflexivity. }
  destruct(U(locals s 0)<?U(locals s 1));cbn[andb bind]in Run|-*.
  2:{ injection Run as Signal State;subst signal final;exists(UnescapeEnd(locals s 0)(locals s 2));repeat split;reflexivity. }
  destruct(step p(exec p fuel)(unescapeIteration validName byteName hexName nextName)s)
    as[[r mid]|error]eqn:Step;cbn[bind]in Run;[|discriminate].
  destruct(unescape_iteration p fuel classes validName byteName valueName hexName nextName s r mid Valid Bytes Hex Name Next Step)
    as[result[Model[Memory[Ending Result]]]];rewrite Model.
  destruct result as[|next start].
  - subst r;cbn[bind]in Run;injection Run as Signal State;subst signal final;exists UnescapeRejected;auto.
  - destruct Result as[Normal[Index Start]];subst r;cbn[bind]in Run.
    change(exec p fuel(unescapeLoop validName byteName hexName nextName)mid=Ok(signal,final))in Run.
    destruct(IH mid signal final Run)as[result[After[Final[End Result]]]].
    rewrite Memory,Index,Start,Ending in After;exists result;split;[exact After|split;[rewrite Final;exact Memory|]].
    split;[rewrite End;exact Ending|exact Result].
Qed.
Print Assumptions unescape_loop.
End AguaLFrontUnescapeLoop.
