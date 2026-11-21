(** Successful actual literal nodes expose the real pool constructor and
    interner calls, together with both original slice guards. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFirstCallAccepted AguaLFrontNodeLiteralCode AguaLFrontNodeLiteralRun.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFirstCallAccepted AguaLFrontNodeLiteralCode AguaLFrontNodeLiteralRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeLiteralAccepted.
Theorem node_literal_accepted stringKind p fuel name putName internName s a b values final:
 lookup p name=Some(exactNodeLiteral stringKind putName internName)->
 invoke p(exec p(Datatypes.S fuel))name[a;b]s=Ok(values,final)->
 (stringKind=true->a<>W 0) /\exists putValues written returned,
 invoke p(exec p fuel)putName[a;b]s=Ok(putValues,written) /\
 U(nodeLiteralIndexValue(hd(W 0)putValues))<=U(nodeLiteralLimit(heap written)(hd(W 0)putValues)) /\
 U(hd(W 0)(tl putValues))<=U(evalBin BSub(nodeLiteralLimit(heap written)(hd(W 0)putValues))(nodeLiteralIndexValue(hd(W 0)putValues))) /\
 invoke p(exec p fuel)internName[hd(W 0)putValues;hd(W 0)(tl putValues)]written=Ok(returned,final) /\values=[hd(W 0)returned].
Proof.
 intros Lookup Run;rewrite(node_literal_run stringKind p fuel name putName internName s a b Lookup)in Run.
 assert(Allowed:stringKind=true->a<>W 0).
 { intros Kind Zero;subst stringKind a;change(Error(Aborted(W 0))=Ok(values,final))in Run;discriminate. }
 assert(Calls:nodeLiteralCallsRun p(exec p fuel)putName internName a b s=Ok(values,final)).
 { unfold nodeLiteralRun in Run;destruct stringKind;[destruct(eqb a(W 0));[discriminate|exact Run]|exact Run]. }
 unfold nodeLiteralCallsRun in Calls;destruct(invoke p(exec p fuel)putName[a;b]s)as[[putValues written]|error]eqn:Put;cbn[bind]in Calls;[|discriminate].
 unfold nodeLiteralAfterRun in Calls.
 destruct(U(nodeLiteralLimit(heap written)(hd(W 0)putValues))<?U(nodeLiteralIndexValue(hd(W 0)putValues)))eqn:Offset;[discriminate|].
 destruct(U(evalBin BSub(nodeLiteralLimit(heap written)(hd(W 0)putValues))(nodeLiteralIndexValue(hd(W 0)putValues)))<?U(hd(W 0)(tl putValues)))eqn:Count;[discriminate|].
 apply Z.ltb_ge in Offset,Count;destruct(first_call_accepted _ values final Calls)as[returned[Intern Values]].
 split;[exact Allowed|exists putValues,written,returned;repeat split;assumption].
Qed.
End AguaLFrontNodeLiteralAccepted.
Print Assumptions AguaLFrontNodeLiteralAccepted.node_literal_accepted.
