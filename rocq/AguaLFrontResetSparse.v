(** All three retained sparse maps become empty under the executed resets;
    each clear preserves the other maps, including nonempty old contents. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaMemoRelation AguaLArenaMemoClearCode AguaLArenaMemoClearEmpty
 AguaLFrontIdSparseRelation AguaLFrontResetCalls AguaLFrontResetFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaMemoRelation AguaLArenaMemoClearCode AguaLArenaMemoClearEmpty
 AguaLFrontIdSparseRelation AguaLFrontResetCalls AguaLFrontResetFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontResetSparse.
Theorem reset_sparse_empty m names levels exprs:
 FrontSparseRelation(MemoSchema 72(W 64))m names->
 FrontSparseRelation(MemoSchema 73(W 66))m levels->
 FrontSparseRelation(MemoSchema 74(W 68))m exprs->
 ResetSparseAccepted m->
 FrontSparseRelation(MemoSchema 72(W 64))(resetSparseMemory m)(fun _=>None)/\
 FrontSparseRelation(MemoSchema 73(W 66))(resetSparseMemory m)(fun _=>None)/\
 FrontSparseRelation(MemoSchema 74(W 68))(resetSparseMemory m)(fun _=>None).
Proof.
 intros Names Levels Exprs[[NG[NB NN]][[LG[LB LN]][EG[EB EN]]]].
 set(n:=memoClearMemory(MemoSchema 72(W 64))m)in *.
 set(l:=memoClearMemory(MemoSchema 73(W 66))n)in *.
 set(e:=memoClearMemory(MemoSchema 74(W 68))l).
 assert(Names1:FrontSparseRelation(MemoSchema 72(W 64))n (fun _=>None)).
 { unfold n;apply memo_clear_empty with(table:=names);[discriminate|exact Names|exact NB|apply eqb_false;exact NG]. }
 assert(Levels1:FrontSparseRelation(MemoSchema 73(W 66))n levels).
 { unfold n;apply clear_sparse_preserve;[discriminate|discriminate|discriminate|exact Levels]. }
 assert(Exprs1:FrontSparseRelation(MemoSchema 74(W 68))n exprs).
 { unfold n;apply clear_sparse_preserve;[discriminate|discriminate|discriminate|exact Exprs]. }
 assert(Names2:FrontSparseRelation(MemoSchema 72(W 64))l (fun _=>None)).
 { unfold l;apply clear_sparse_preserve;[discriminate|discriminate|discriminate|exact Names1]. }
 assert(Levels2:FrontSparseRelation(MemoSchema 73(W 66))l (fun _=>None)).
 { unfold l;apply memo_clear_empty with(table:=levels);[discriminate|exact Levels1|exact LB|apply eqb_false;exact LG]. }
 assert(Exprs2:FrontSparseRelation(MemoSchema 74(W 68))l exprs).
 { unfold l;apply clear_sparse_preserve;[discriminate|discriminate|discriminate|exact Exprs1]. }
 assert(Names3:FrontSparseRelation(MemoSchema 72(W 64))e (fun _=>None)).
 { unfold e;apply clear_sparse_preserve;[discriminate|discriminate|discriminate|exact Names2]. }
 assert(Levels3:FrontSparseRelation(MemoSchema 73(W 66))e (fun _=>None)).
 { unfold e;apply clear_sparse_preserve;[discriminate|discriminate|discriminate|exact Levels2]. }
 assert(Exprs3:FrontSparseRelation(MemoSchema 74(W 68))e (fun _=>None)).
 { unfold e;apply memo_clear_empty with(table:=exprs);[discriminate|exact Exprs2|exact EB|apply eqb_false;exact EG]. }
 exact(conj Names3(conj Levels3 Exprs3)).
Qed.
End AguaLFrontResetSparse.
Print Assumptions AguaLFrontResetSparse.reset_sparse_empty.
