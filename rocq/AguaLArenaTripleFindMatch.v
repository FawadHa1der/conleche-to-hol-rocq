(** Successful checked loads in the actual triple comparison implement its
    physical record predicate, including short-circuit evaluation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPairFields AguaLArenaTripleExprLayout AguaLArenaTripleFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPairFields AguaLArenaTripleExprLayout AguaLArenaTripleFindCode.
Unset Implicit Arguments.
Module AguaLArenaTripleFindMatch.
Local Opaque U W.
Lemma triple_find_packed kind s v:evalE(tripleFindPacked kind)s=Ok v->
 v=field(constructorSchema(tripleExprConstructor kind))(heap s)(locals s 0)(sub(locals s 5)(W 1))(W 0).
Proof.
 unfold tripleFindPacked;cbn[evalE evalBin bind];fold mul sub;unfold ld64,checked.
 destruct(getZ(words(heap s)(tierA(tripleRecordArray kind)(locals s 0)))
 (U(mul(sub(locals s 5)(W 1))(W 2))))as[w|]eqn:Read;[|discriminate].
 intro E;injection E as E;subst v;unfold field,address,readWord,getD,tripleRecordArray in *;
 destruct kind;cbn[tripleExprConstructor constructorSchema recordArray recordWidth]in *;
 rewrite add_zero,Read;reflexivity.
Qed.
Lemma triple_find_low kind s v:evalE(tripleFindLow kind)s=Ok v->
 v=tripleFirst kind(heap s)(locals s 0)(sub(locals s 5)(W 1)).
Proof.
 change ((w<-evalE(tripleFindPacked kind)s;;Ok(evalBin BAnd w(W 4294967295)))=Ok v->v=tripleFirst kind(heap s)(locals s 0)(sub(locals s 5)(W 1))).
 destruct(evalE(tripleFindPacked kind)s)as[w|error]eqn:Read;cbn[bind];[|discriminate].
 intro E;injection E as E;subst v;fold(evalBin BAnd w(W 4294967295));rewrite key_low_instruction,(triple_find_packed kind s w Read);reflexivity.
Qed.
Lemma triple_find_high kind s v:evalE(tripleFindHigh kind)s=Ok v->
 v=packedFieldHigh(constructorSchema(tripleExprConstructor kind))(heap s)(locals s 0)(sub(locals s 5)(W 1)).
Proof.
 change ((w<-evalE(tripleFindPacked kind)s;;Ok(evalBin BShr w(W 32)))=Ok v->v=packedFieldHigh(constructorSchema(tripleExprConstructor kind))(heap s)(locals s 0)(sub(locals s 5)(W 1))).
 destruct(evalE(tripleFindPacked kind)s)as[w|error]eqn:Read;cbn[bind];[|discriminate].
 intro E;injection E as E;subst v;fold(evalBin BShr w(W 32));rewrite key_high_instruction,(triple_find_packed kind s w Read);reflexivity.
Qed.
Lemma triple_find_wide kind s v:evalE(tripleFindWide kind)s=Ok v->
 v=field(constructorSchema(tripleExprConstructor kind))(heap s)(locals s 0)(sub(locals s 5)(W 1))(W 1).
Proof.
 unfold tripleFindWide;cbn[evalE evalBin bind];fold mul sub add;unfold ld64,checked.
 destruct(getZ(words(heap s)(tierA(tripleRecordArray kind)(locals s 0)))
 (U(add(mul(sub(locals s 5)(W 1))(W 2))(W 1))))as[w|]eqn:Read;[|discriminate].
 intro E;injection E as E;subst v;unfold field,address,readWord,getD,tripleRecordArray in *;
 destruct kind;cbn[tripleExprConstructor constructorSchema recordArray recordWidth]in *;
 rewrite Read;reflexivity.
Qed.
Theorem triple_find_match kind s b:evalC(tripleFindMatch kind)s=Ok b->
 b=tripleMatch kind(heap s)(locals s 0)(locals s 10)(locals s 11)(locals s 12)(sub(locals s 5)(W 1)).
Proof.
 destruct kind;unfold tripleFindMatch;cbn[evalC evalCmp];
 repeat match goal with
 | |-context[evalE ?e ?s]=>destruct(evalE e s)as[?|?]eqn:?;cbn[bind];try discriminate
 | |-context[if eqb ?x ?y then _ else _]=>destruct(eqb x y)eqn:?;cbn[bind];try discriminate
 end;
 intro Run;injection Run as Result;subst b;
 repeat match goal with
 |H:evalE(tripleFindLow _) _=Ok _|-_=>apply triple_find_low in H
 |H:evalE(tripleFindHigh _) _=Ok _|-_=>apply triple_find_high in H
 |H:evalE(tripleFindWide _) _=Ok _|-_=>apply triple_find_wide in H
 |H:evalE(Var _) _=Ok _|-_=>cbn[evalE]in H;injection H as H;subst
 end;
 unfold tripleMatch,tripleSecond,tripleThird;cbn[tripleExprConstructor]in *;
 repeat match goal with H : ?x = ?y |- context[?y]=>rewrite <-H end;
 repeat match goal with H : eqb _ _ = _ |- _=>rewrite H end;reflexivity.
Qed.
End AguaLArenaTripleFindMatch.
Print Assumptions AguaLArenaTripleFindMatch.triple_find_match.
