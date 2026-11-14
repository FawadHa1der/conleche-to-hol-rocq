(** One real unescape iteration: the input load, plain-byte advancement,
    raw-run validator, and escape helper calls preserve the physical heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontEscapeSur AguaLFrontUtf8CharModel AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeSlash.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
  AguaLFrontEscapeSur AguaLFrontUtf8CharModel AguaLFrontUnescapeCode AguaLFrontUnescapeContracts AguaLFrontUnescapeSlash.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUnescapeIteration.
Local Opaque word byte U W B UB add eqb unescapeSlash unescapeSlashModel.
Theorem unescape_iteration p fuel classes validName byteName valueName hexName nextName s signal final :
  Utf8ValidContract p classes validName ->
  lookup p byteName=Some exactFrontByteIn -> lookup p valueName=Some exactFrontHexValue ->
  lookup p hexName=Some(exactFrontHex4 byteName valueName) -> UNextContract p nextName ->
  step p(exec p fuel)(unescapeIteration validName byteName hexName nextName)s=Ok(signal,final) ->
  exists result,unescapeIterationModel fuel(heap s)classes(locals s 0)(locals s 2)(locals s 1)=Some result /\
    heap final=heap s /\ locals final 1=locals s 1 /\
    match result with UnescapeBad=>signal=Returned[W 0]
    |UnescapeNext next start=>signal=Normal /\ locals final 0=next /\ locals final 2=start end.
Proof.
  intros Valid Bytes Hex Name Next Run;unfold unescapeIteration,unescapeAt in Run;escape_reduce Run.
  unfold ld8,mapResult,checked in Run.
  destruct(getZ(bytes(heap s)243)(U(locals s 0)))as[c|]eqn:Read;cbn[bind]in Run;[|discriminate].
  escape_reduce Run;unfold unescapeIterationModel,utf8InputByte,getD;rewrite Read.
  destruct(eqb(W(UB c))(W 92))eqn:Slash;escape_reduce Run.
  - destruct(unescape_slash p fuel classes validName byteName valueName hexName nextName
      (setLoc s 3(W(UB c)))signal final Valid Bytes Hex Name Next Run)as[result[Model[Memory[Ending Result]]]].
    cbn[heap locals setLoc Nat.eqb]in Model,Memory,Ending;exists result;auto.
  - injection Run as Signal State;subst signal final;exists(UnescapeNext(add(locals s 0)(W 1))(locals s 2));
      repeat split;reflexivity.
Qed.
Print Assumptions unescape_iteration.
End AguaLFrontUnescapeIteration.
