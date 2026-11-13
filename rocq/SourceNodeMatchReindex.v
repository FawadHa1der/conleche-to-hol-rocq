(** Preserve a class's actual later-environment matcher while replaying
    only the old positivity services in the updated lookup context.
    This supplies mixed-run metadata without transporting checker soundness. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv
  NestedContextReindex NestedContextSyntax NestedContextRecords NestedPosReindex
  SourcePosTree SourceNodeRuns SourceNodeReadback SourceNodeMatch.
Unset Implicit Arguments.
Module SourceNodeMatchReindex.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Reindex.
Variables(ctx:NestCtx)(find:Name->option ConstantInfo).
Local Abbreviation next:=(NestedContextReindex.withFind ctx find).
Theorem matches:forall ops env p tys major t,
  SourceNodeMatch.Matches ops env p tys ctx major t<->SourceNodeMatch.Matches ops env p tys next major t.
Proof.
  intros;unfold SourceNodeMatch.Matches.
  assert(args:map(SourceNodeReadback.readback ctx(SourcePosTree.occurrence t))(keyArgs(SourcePosTree.key t))=
    map(SourceNodeReadback.readback next(SourcePosTree.occurrence t))(keyArgs(SourcePosTree.key t))).
  { apply map_ext;intro e;apply NestedContextSyntax.readback. }
  rewrite args;reflexivity.
Qed.
Hypothesis inds:forall n,NestedContextReindex.indView(ctxFind ctx n)=NestedContextReindex.indView(find n).
Hypothesis containers:forall n,Name_mem n(ctxNames ctx)=false->nestContainer ctx n=nestContainer next n.
Hypothesis groups:forall n,Name_mem n(ctxNames ctx)=false->n<>quotName->forall np,
  groupCtors ctx np(n::nestFrameMates ctx n)=groupCtors next np(n::nestFrameMates ctx n).
Theorem replay:forall walkOps envI envC checkOps p tys major t,
  SourceNodeRuns.Runs walkOps envI ctx t->SourceNodeMatch.Matches checkOps envC p tys ctx major t->
  SourceNodeRuns.Runs(NestedPosReindex.pinned walkOps envI)envC next t /\
    SourceNodeMatch.Matches checkOps envC p tys next major t.
Proof.
  intros walkOps envI envC checkOps p tys major t run matched;split.
  - apply(proj1(NestedPosReindex.runs walkOps envI envC next t)).
    exact(proj1(NestedContextRecords.runs ctx find inds containers groups walkOps envI t)run).
  - exact(proj1(matches checkOps envC p tys major t)matched).
Qed.
End Reindex.
End SourceNodeMatchReindex.
Print Assumptions SourceNodeMatchReindex.replay.
