(** Exact conversion of the direct source scanner's name/level records into
    the frontend's applied line constructors. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaLFrontNatIds AguaLFrontLevelLine
 AguaLFrontSourceLevelApplyArguments ScanTypes.
Import X64Words AguaLFrontNatIds AguaLFrontLevelLine AguaLFrontSourceLevelApplyArguments ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceNameLevelLines.
Definition sourceNameLine i record:Frontend.LineRec:=match record with
 |NRStr pre text=>Frontend.LRNameStr i pre text|NRNum pre n=>Frontend.LRNameNum i pre n end.
Definition sourceLevelLine i record:Frontend.LineRec:=match record with
 |LRSucc u=>Frontend.LRLevelSucc i u|LRMax u v=>Frontend.LRLevelMax i u v
 |LRIMax u v=>Frontend.LRLevelIMax i u v|LRParam n=>Frontend.LRLevelParam i n end.
Local Opaque wordId.
Theorem source_level_line i record tag index a b:
 wordId index=i->LevelApplication record tag a b->
 frontLevelLine index(sub tag(W 2))a b=Some(sourceLevelLine i record).
Proof.
 intro Index;destruct record as[u|u v|u v|n];cbn[LevelApplication];intros[Tag Values];subst tag.
 - change(Some(Frontend.LRLevelSucc(wordId index)(wordId a))=Some(Frontend.LRLevelSucc i u)).
   rewrite Index,Values;reflexivity.
 - change(Some(Frontend.LRLevelMax(wordId index)(wordId a)(wordId b))=Some(Frontend.LRLevelMax i u v)).
   destruct Values as[A B];rewrite Index,A,B;reflexivity.
 - change(Some(Frontend.LRLevelIMax(wordId index)(wordId a)(wordId b))=Some(Frontend.LRLevelIMax i u v)).
   destruct Values as[A B];rewrite Index,A,B;reflexivity.
 - change(Some(Frontend.LRLevelParam(wordId index)(wordId a))=Some(Frontend.LRLevelParam i n)).
   rewrite Index,Values;reflexivity.
Qed.
End AguaLFrontSourceNameLevelLines.
Print Assumptions AguaLFrontSourceNameLevelLines.source_level_line.
