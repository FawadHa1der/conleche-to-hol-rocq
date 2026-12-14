(** F5 source-only candidate: the literal pn_arm expression readers.
    Successful checked loads, rather than unchecked default reads, determine
    the returned values. No statement/call execution, recursive result,
    interpreter-fuel bound or source-word-fuel modification is asserted. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph
 AguaLArenaNameStores AguaLArenaLevelColumnCode AguaLArenaHandleTagTable
 AguaLArenaHandleBitOps AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameStringBytes AguaLArenaNameStringSlices AguaLTypedNameStringQuery
 AguaLArenaNamePromotionReadback AguaLArenaTypedNamePromotionReaders AguaCheckerSourceData.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNameStores
 AguaLArenaLevelColumnCode AguaLArenaHandleTagTable AguaLArenaHandleBitOps
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameStringBytes
 AguaLArenaNameStringSlices AguaLTypedNameStringQuery AguaLArenaNamePromotionReadback
 AguaLArenaTypedNamePromotionReaders.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionReaderExpr.

Definition pnArmTagRead := Ldc AguaCheckerSourceData0000(handleTagExpr(Var 1)).
Definition pnArmTierRead := handleTierExpr(Var 1).
Definition pnArmIndexRead := handleIndexExpr(Var 1).
Definition pnArmWidthGuard := Compare Ult(Const(W 4294967295))(Var 1).
Definition pnArmClosedGuard := CAnd(Compare Ne(Var 3)(Const(W 0)))
 (Compare Eq(Ld64 1(Const(W 1)))(Const(W 0))).
Definition pnArmCountRead node := Ld64 1(Binary BAdd
 (Const(countAddress(constructorSchema(nameArmConstructor node))))(Var 3)).
Definition pnArmCountGuard node := Compare Ule(pnArmCountRead node)(Var 4).
Definition pnArmStringParent := Ld64T 35(Var 3)(Binary BMul(Var 4)(Const(W 4))).
Definition pnArmStringOffset := Ld64T 35(Var 3)
 (Binary BAdd(Binary BMul(Var 4)(Const(W 4)))(Const(W 1))).
Definition pnArmStringLength := Ld64T 35(Var 3)
 (Binary BAdd(Binary BMul(Var 4)(Const(W 4)))(Const(W 2))).
Definition pnArmNumberParent := Ld64T 37(Var 3)(Binary BMul(Var 4)(Const(W 2))).
Definition pnArmNumberValue := Ld64T 37(Var 3)
 (Binary BAdd(Binary BMul(Var 4)(Const(W 2)))(Const(W 1))).

Theorem pn_arm_literal_count_reads parent payload number :
 pnArmCountRead NodeAnon=Ld64 1(Binary BAdd(Const(W 34))(Var 3)) /\
 pnArmCountRead(NodeStr parent payload)=Ld64 1(Binary BAdd(Const(W 36))(Var 3)) /\
 pnArmCountRead(NodeNum parent number)=Ld64 1(Binary BAdd(Const(W 38))(Var 3)).
Proof. repeat split;reflexivity. Qed.

Theorem pn_arm_literal_tag_table : AguaCheckerSourceData0000=arenaTagTable.
Proof. reflexivity. Qed.
Local Opaque U W add mul eqb.
Lemma pn_arm_checked_read m a i value : ld64 m a i=Ok value -> readWord m a i=value.
Proof.
 unfold ld64,readWord,getD;destruct(getZ(words m a)(U i));cbn[checked].
 - intro Read;injection Read as Eq;exact Eq.
 - discriminate.
Qed.

Local Opaque ld64.
Theorem pn_arm_handle_expr_reads s g : evalE pnArmTagRead s=Ok g ->
 g=handleTagWord arenaTagTable(locals s 1) /\
 evalE pnArmTierRead s=Ok(handleTierWord(locals s 1)) /\
 evalE pnArmIndexRead s=Ok(handleIndexWord(locals s 1)).
Proof.
 cbn[pnArmTagRead handleTagExpr evalE bind];rewrite pn_arm_literal_tag_table.
 intro Lookup. change(ldc arenaTagTable(handleTagSelector(locals s 1))=Ok g) in Lookup.
 revert Lookup.
 unfold ldc,handleTagWord,getD;destruct(getZ arenaTagTable(U(handleTagSelector(locals s 1))));
 cbn[checked mapResult bind];[|discriminate].
 intro Read;injection Read as Eq;subst g;split;[reflexivity|split;reflexivity].
Qed.

Theorem pn_arm_width_guard s h : locals s 1=encode(h:handle NameKind) ->
 evalC pnArmWidthGuard s=Ok false.
Proof.
 intro Handle;cbn[pnArmWidthGuard evalC evalE evalCmp bind];rewrite Handle.
 rewrite(word_constant_value 4294967295)by(unfold wordModulus;lia).
 rewrite(proj2(Z.ltb_ge 4294967295 (U(encode h)))ltac:(pose proof(encoded_handle_fit NameKind h);unfold hmodulus in *;lia)).
 reflexivity.
Qed.

Theorem pn_arm_closed_guard s :
 (locals s 3<>W 0 -> readWord(heap s)(tier0 1)(W 1)<>W 0) ->
 forall b,evalC pnArmClosedGuard s=Ok b -> b=false.
Proof.
 intros Open b;cbn[pnArmClosedGuard evalC evalE evalCmp bind].
 destruct(eqb(locals s 3)(W 0))eqn:Tier;cbn[negb bind].
 - intro Run;injection Run;auto.
 - destruct(ld64(heap s)(tier0 1)(W 1))as[flag|error]eqn:Read;cbn[bind];[|discriminate].
   assert(Flag:flag<>W 0).
   { rewrite <-(pn_arm_checked_read _ _ _ _ Read);apply Open;apply(proj1(eqb_false _ _));exact Tier. }
   rewrite(proj2(eqb_false _ _)Flag);intro Run;injection Run;auto.
Qed.

Theorem pn_arm_count_read s node value : evalE(pnArmCountRead node)s=Ok value ->
 value=count(constructorSchema(nameArmConstructor node))(heap s)(locals s 3).
Proof.
 cbn[pnArmCountRead evalE bind];intro Read;symmetry;apply pn_arm_checked_read;exact Read.
Qed.

Theorem pn_arm_count_guard s node b :
 NameArmRecord(heap s)(locals s 3)(locals s 4)node ->
 evalC(pnArmCountGuard node)s=Ok b -> b=false.
Proof.
 intros[Inside Fields];change(bind(evalE(pnArmCountRead node)s)
  (fun value=>Ok(evalCmp Ule value(locals s 4)))=Ok b -> b=false).
 destruct(evalE(pnArmCountRead node)s)as[value|error]eqn:Read;cbn[bind];[|discriminate].
 rewrite(pn_arm_count_read s node value Read);cbn[evalCmp].
 rewrite(proj2(Z.leb_gt _ _)Inside);intro Run;injection Run;auto.
Qed.

Lemma pn_arm_mul_read s a width value :
 evalE(Ld64T a(Var 3)(Binary BMul(Var 4)(Const width)))s=Ok value ->
 readWord(heap s)(tierA a(locals s 3))(mul(locals s 4)width)=value.
Proof. cbn[evalE bind];apply pn_arm_checked_read. Qed.
Lemma pn_arm_add_read s a width slot value :
 evalE(Ld64T a(Var 3)(Binary BAdd(Binary BMul(Var 4)(Const width))(Const slot)))s=Ok value ->
 readWord(heap s)(tierA a(locals s 3))(add(mul(locals s 4)width)slot)=value.
Proof. cbn[evalE bind];apply pn_arm_checked_read. Qed.

Theorem pn_arm_string_expr_reads st s h parent payload q offset length :
 NameStores(nStoreGraph st)(heap s) -> NStoreStringsValid st -> NameStringSlices(heap s) ->
 nStoreView st h=Some(NString parent payload) ->
 locals s 3=handleTierWord(encode h) -> locals s 4=handleIndexWord(encode h) ->
 evalE pnArmStringParent s=Ok q -> evalE pnArmStringOffset s=Ok offset ->
 evalE pnArmStringLength s=Ok length ->
 q=encode parent /\ StringQuery(heap s)offset length payload.
Proof.
 intros Stores Valid Slices View Tier Index Parent Offset Length.
 pose proof(pn_arm_mul_read s 35(W 4)q Parent)as P.
 pose proof(pn_arm_add_read s 35(W 4)(W 1)offset Offset)as O.
 pose proof(pn_arm_add_read s 35(W 4)(W 2)length Length)as L.
 rewrite Tier,Index in P,O,L.
 destruct(name_arm_string_query st(heap s)h parent payload Stores Valid Slices View)as[Prefix Query].
 unfold field,address in Prefix,Query;cbn[constructorSchema recordArray recordWidth]in Prefix,Query.
 rewrite add_zero in Prefix;rewrite P in Prefix;rewrite O,L in Query;split;assumption.
Qed.

Theorem pn_arm_number_expr_reads st s h parent number q value :
 NameStores(nStoreGraph st)(heap s) -> NStoreNumbersFit st ->
 nStoreView st h=Some(NNumber parent number) ->
 locals s 3=handleTierWord(encode h) -> locals s 4=handleIndexWord(encode h) ->
 evalE pnArmNumberParent s=Ok q -> evalE pnArmNumberValue s=Ok value ->
 q=encode parent /\ value=W(Z.of_nat number) /\ Z.to_nat(U value)=number.
Proof.
 intros Stores Fits View Tier Index Parent Number.
 pose proof(pn_arm_mul_read s 37(W 2)q Parent)as P.
 pose proof(pn_arm_add_read s 37(W 2)(W 1)value Number)as N.
 rewrite Tier,Index in P,N.
 pose proof(name_arm_number_read st(heap s)h parent number Stores Fits View)as Record.
 cbn zeta in Record;unfold field,address in Record;cbn[constructorSchema recordArray recordWidth]in Record.
 rewrite add_zero,P,N in Record;exact Record.
Qed.

End AguaLArenaNamePromotionReaderExpr.
Print Assumptions AguaLArenaNamePromotionReaderExpr.pn_arm_literal_count_reads.
Print Assumptions AguaLArenaNamePromotionReaderExpr.pn_arm_literal_tag_table.
Print Assumptions AguaLArenaNamePromotionReaderExpr.pn_arm_checked_read.
Print Assumptions AguaLArenaNamePromotionReaderExpr.pn_arm_handle_expr_reads.
Print Assumptions AguaLArenaNamePromotionReaderExpr.pn_arm_width_guard.
Print Assumptions AguaLArenaNamePromotionReaderExpr.pn_arm_closed_guard.
Print Assumptions AguaLArenaNamePromotionReaderExpr.pn_arm_count_read.
Print Assumptions AguaLArenaNamePromotionReaderExpr.pn_arm_count_guard.
Print Assumptions AguaLArenaNamePromotionReaderExpr.pn_arm_mul_read.
Print Assumptions AguaLArenaNamePromotionReaderExpr.pn_arm_add_read.
Print Assumptions AguaLArenaNamePromotionReaderExpr.pn_arm_string_expr_reads.
Print Assumptions AguaLArenaNamePromotionReaderExpr.pn_arm_number_expr_reads.
