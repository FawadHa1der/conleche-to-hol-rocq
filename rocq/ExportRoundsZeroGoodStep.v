(** Every actual round-zero record step preserves all stored good entries. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax ScanTypes ExportRoundBuilders ExportRoundsCounterOrder ExportRoundsTagged
 ExportRoundsEmbedding ExportRoundsZeroLookup ExportRoundsZero ExportRoundsRecordKeys ExportRoundsZeroInvariant
 ExportRoundsZeroEntries ExportRoundsZeroGood.
Import ListNotations ScanTypes ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsEmbedding ExportRoundsZeroLookup ExportRoundsZero.
Unset Implicit Arguments.
Module ExportRoundsZeroGoodStep.
Theorem step_good defaults P c0 recs p c s r:
 ExportRoundsZeroInvariant.TablesInv s(firstn p recs)->ExportRoundsZeroGood.EntriesAll P c0 recs s(firstn p recs)->
 nth_error recs p=Some r->bad(step defaults P c0 c p r s)=false->
 ExportRoundsZeroGood.EntriesAll P c0 recs(step defaults P c0 c p r s)(firstn(S p)recs).
Proof.
 intros Inv Old Found;pose proof Inv as[NI[LI EI]];pose proof Old as[NG[LG EG]].
 rewrite(take_next LineRec recs p r Found);unfold ExportRoundsZeroGood.EntriesAll;
 rewrite !ExportRoundsRecordKeys.append;destruct r;cbn[step ExportRoundsRecordKeys.idsT ExportRoundsRecordKeys.idAt];rewrite ?app_nil_r.
 - destruct(outOfOrder Name(names s)i);[discriminate|].
   destruct(ExportRoundBuilders.nameOf Miss(lk defaults P c0 c s)r)as[miss|value]eqn:Run.
   + destruct miss;[|discriminate];intro Good;cbn[names levels expressions];split;[|split;assumption].
     apply ExportRoundsZeroEntries.push;[exact NI|exact NG|discriminate].
   + intro Good;cbn[names levels expressions];split;[|split;assumption].
     apply ExportRoundsZeroEntries.push;[exact NI|exact NG|intro].
     apply(ExportRoundsZeroGood.entry defaults P c0 recs p c s(LRName i r)N i(NameValue value)Inv Old Found eq_refl).
     cbn[lineVal];rewrite Run;reflexivity.
 - destruct(outOfOrder Level(levels s)i);[discriminate|].
   destruct(ExportRoundBuilders.levelOf Miss(lk defaults P c0 c s)r)as[miss|value]eqn:Run.
   + destruct miss;[|discriminate];intro Good;cbn[names levels expressions];split;[exact NG|split;[|exact EG]].
     apply ExportRoundsZeroEntries.push;[exact LI|exact LG|discriminate].
   + intro Good;cbn[names levels expressions];split;[exact NG|split;[|exact EG]].
     apply ExportRoundsZeroEntries.push;[exact LI|exact LG|intro].
     apply(ExportRoundsZeroGood.entry defaults P c0 recs p c s(LRLevel i r)L i(LevelValue value)Inv Old Found eq_refl).
     cbn[lineVal];rewrite Run;reflexivity.
 - destruct(outOfOrder Expr(expressions s)i);[discriminate|].
   destruct(ExportRoundBuilders.exprOf Miss Fail(lk defaults P c0 c s)r)as[miss|value]eqn:Run.
   + destruct miss;[|discriminate];intro Good;cbn[names levels expressions];split;[exact NG|split;[exact LG|]].
     apply ExportRoundsZeroEntries.push;[exact EI|exact EG|discriminate].
   + intro Good;cbn[names levels expressions];split;[exact NG|split;[exact LG|]].
     apply ExportRoundsZeroEntries.push;[exact EI|exact EG|intro].
     apply(ExportRoundsZeroGood.entry defaults P c0 recs p c s(LRExpr i r)E i(ExprValue value)Inv Old Found eq_refl).
     cbn[lineVal];rewrite Run;reflexivity.
 - intro;split;[exact NG|split;assumption].
 - intro;split;[exact NG|split;assumption].
 - intro;split;[exact NG|split;assumption].
Qed.
End ExportRoundsZeroGoodStep.
Print Assumptions ExportRoundsZeroGoodStep.step_good.
