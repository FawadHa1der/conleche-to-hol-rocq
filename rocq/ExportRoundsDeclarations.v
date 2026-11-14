(** Exact declaration pass over finished prior/window tables. Source errors and
    declined declarations both take the source's failing option branch. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportC ExportRoundsPages ExportRoundsCounters
 ExportRoundsSegment ExportRoundsWindow ExportRoundsZero.
Import ListNotations ScanTypes ExportRoundsCounters.
Unset Implicit Arguments.
Module ExportRoundsDeclarations.
Definition view A prior seg lo j:=if j<?lo then ExportRoundsPages.get A prior j else ExportRoundsSegment.get A seg j.
Definition vN P W b:=lookup Name ExportC.Names(view Name(ExportRoundsPages.names P)(ExportRoundsWindow.names W)(names(ExportRoundsWindow.c0 W)))b.
Definition vL P W b:=lookup Level ExportC.Levels(view Level(ExportRoundsPages.levels P)(ExportRoundsWindow.levels W)(levels(ExportRoundsWindow.c0 W)))b.
Definition vE P W b:=lookup Expr ExportC.Expressions(view Expr(ExportRoundsPages.expressions P)(ExportRoundsWindow.expressions W)(expressions(ExportRoundsWindow.c0 W)))b.
Definition lk P W ct:=ExportC.mkLk(vN P W(names ct))(vL P W(levels ct))(vE P W(expressions ct)).
Fixpoint runList P W records ct acc:=match records with
 |[]=>Some acc
 |LRDecl d::rs=>match ExportC.declOf(lk P W ct)d with inr value=>runList P W rs ct(acc++[value])|inl _=>None end
 |r::rs=>runList P W rs(step ct r)acc end.
Definition go P W records i ct acc:=runList P W(skipn i records)ct acc.
Definition chunkDecls P W c records:=go P W records 0(ExportRoundsWindow.start W c)[].
Theorem source P W records i ct acc:go P W records i ct acc=
 if i<?length records then match nth i records LRBlank with
 |LRDecl d=>match ExportC.declOf(lk P W ct)d with inr value=>go P W records(S i)ct(acc++[value])|inl _=>None end
 |r=>go P W records(S i)(step ct r)acc end else Some acc.
Proof.
 unfold go;destruct(i<?length records)eqn:Inside.
 - apply Nat.ltb_lt in Inside;rewrite(ExportRoundsZero.skip_cons LineRec LRBlank records i Inside);destruct(nth i records LRBlank);reflexivity.
 - apply Nat.ltb_ge in Inside;rewrite skipn_all2 by exact Inside;reflexivity.
Qed.
End ExportRoundsDeclarations.
Print Assumptions ExportRoundsDeclarations.source.
