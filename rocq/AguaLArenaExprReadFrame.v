(** Complete physical expression readback is preserved by explicit arena
    read frames and unchanged pool words, including every literal record. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
 AguaLArenaPool AguaLArenaNamePoolBytes AguaLArenaPairFields AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
 AguaLArenaPool AguaLArenaNamePoolBytes AguaLArenaPairFields AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprReadFrame.
Lemma expr_pool_words_read_frame m mf:(forall address,poolRead mf address=poolRead m address)->
 forall offset length,exprPoolWords mf offset length=exprPoolWords m offset length.
Proof. intros Pool offset length;unfold exprPoolWords;apply map_ext;intro i;apply Pool. Qed.
Lemma expr_pool_bytes_read_frame m mf:(forall address,poolRead mf address=poolRead m address)->
 forall offset length,namePoolBytes mf offset length=namePoolBytes m offset length.
Proof. intros Pool offset length;unfold namePoolBytes;apply map_ext;intro i;now rewrite Pool. Qed.
Lemma expr_literal_read_frame m mf:
 StoreReadFrame(constructorSchema CLit)m mf->(forall address,poolRead mf address=poolRead m address)->
 forall t i,physicalExprLiteral mf t i=physicalExprLiteral m t i.
Proof.
 intros Frame Pool t i;unfold physicalExprLiteral;rewrite !(read_framed_field _ m mf t i _ Frame).
 rewrite(expr_pool_words_read_frame m mf Pool),(expr_pool_bytes_read_frame m mf Pool);reflexivity.
Qed.
Theorem expr_fields_read_frame c m mf:StoreReadFrame(constructorSchema c)m mf->
 (forall address,poolRead mf address=poolRead m address)->forall t i,exprRecordFields c mf t i=exprRecordFields c m t i.
Proof.
 intros Frame Pool t i.
 assert(Fields:forall f,field(constructorSchema c)mf t i f=field(constructorSchema c)m t i f)
 by(intro f;apply read_framed_field;exact Frame).
 destruct c;cbn[exprRecordFields];unfold packedFieldLow,packedFieldHigh;repeat rewrite Fields;try reflexivity.
 now rewrite(expr_literal_read_frame m mf Frame Pool).
Qed.
Lemma expr_rows_read_frame A rows c make m mf t:U t<2->StoreReadFrame(constructorSchema c)m mf->
 (forall address,poolRead mf address=poolRead m address)->
 ExprRowsObserved A rows c make m t->ExprRowsObserved A rows c make mf t.
Proof.
 intros Tier Frame Pool[Count Fields];split.
 - now rewrite(read_frame_count _ m mf Frame t Tier).
 - intros i key Row;rewrite(expr_fields_read_frame c m mf Frame Pool t i);apply Fields;exact Row.
Qed.
Theorem expr_tier_read_frame rows m mf t:U t<2->(forall c,StoreReadFrame(constructorSchema c)m mf)->
 (forall address,poolRead mf address=poolRead m address)->ExprTierObserved rows m t->ExprTierObserved rows mf t.
Proof.
 intros Tier Frames Pool Before;constructor;apply expr_rows_read_frame with(m:=m);try exact Tier;try apply Frames;try exact Pool;
 first[exact(expr_bvars rows m t Before)|exact(expr_fvars rows m t Before)|exact(expr_sorts rows m t Before)|
 exact(expr_consts rows m t Before)|exact(expr_apps rows m t Before)|exact(expr_lams rows m t Before)|
 exact(expr_foralls rows m t Before)|exact(expr_lets rows m t Before)|exact(expr_lits rows m t Before)|exact(expr_projs rows m t Before)].
Qed.
Theorem expr_observed_read_frame graph m mf:(forall c,StoreReadFrame(constructorSchema c)m mf)->
 (forall address,poolRead mf address=poolRead m address)->ExprObserved graph m->ExprObserved graph mf.
Proof.
 intros Frames Pool[Open[P S]];split.
 - rewrite(read_frame_open _ m mf(Frames CBVar));exact Open.
 - split;apply expr_tier_read_frame with(m:=m);try assumption;reflexivity.
Qed.
End AguaLArenaExprReadFrame.
Print Assumptions AguaLArenaExprReadFrame.expr_observed_read_frame.
