(** The actual cached checker behind a located, size-guarded streaming parse.
    Both the pinned prelude and input go through the guarded parser. The
    successful result is exactly the previous complete frontend's result on
    inputs below the pinned 64-bit address limit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportC ExportLocated CachedPending CachedBytePipeline
  CachedConcreteFrontend SourcePreludeBytes SourcePreludeParse SourcePreludeFrontend SourceGuardedPrelude.
Import ListNotations.
Unset Implicit Arguments.
Module SourceGuardedFrontend.
Local Opaque ExportC.parseChunks ExportLocated.parseBytes ExportLocated.parseChunks
  SourcePreludeBytes.bytes SourcePreludeParse.state SourcePreludeParse.declarations
  ExportLocated.addressSpace.
Inductive Failure:=PreludeFailure(reason:ExportLocated.Failure)
  |ParseFailure(reason:ExportLocated.Failure)|CheckFailure(reason:CachedPending.Failure).
Definition builtinPreludeE:ExportLocated.Result(list Declaration):=
  match ExportLocated.parseBytes SourcePreludeBytes.bytes with
  |inl error=>inl error|inr st=>inr(st_decls st)end.
Definition run mode pins chunks:Failure+Env:=match builtinPreludeE with
  |inl error=>inl(PreludeFailure error)
  |inr pre=>match ExportLocated.parseChunks chunks with
    |inl error=>inl(ParseFailure error)
    |inr st=>match CachedConcreteFrontend.prepared mode pins pre(st_decls st)with
      |inl error=>inl(CheckFailure error)|inr out=>inr out end end end.
Theorem builtin_parsed:builtinPreludeE=inr SourcePreludeParse.declarations.
Proof. unfold builtinPreludeE;rewrite SourceGuardedPrelude.parsed;reflexivity. Qed.
Theorem parse_failure:forall mode pins chunks error,
  ExportLocated.parseChunks chunks=inl error->run mode pins chunks=inl(ParseFailure error).
Proof. intros;unfold run;rewrite builtin_parsed,H;reflexivity. Qed.
Theorem accepted_iff:forall mode pins chunks out,
  (run mode pins chunks=inr out<->
   length(concatBytes chunks)<ExportLocated.addressSpace /\SourcePreludeFrontend.run mode pins chunks=inr out).
Proof.
  intros mode pins chunks out;unfold run,SourcePreludeFrontend.run.
  rewrite builtin_parsed,SourcePreludeFrontend.builtin_parsed.
  generalize SourcePreludeParse.declarations;intro pre.
  unfold CachedConcreteFrontend.run,CachedBytePipeline.run.
  split.
  - destruct(ExportLocated.parseChunks chunks)as[error|st]eqn:parse;[discriminate|].
    destruct(CachedConcreteFrontend.prepared mode pins pre(st_decls st))as[error|next]eqn:check;
      [discriminate|intro success;inversion success;subst next].
    destruct(ExportLocated.accepted ExportLocated.addressSpace chunks st ExportLocated.address_positive parse)as[bound same].
    split;[exact bound|rewrite same].
    change(CachedBytePipeline.prepared mode pins(CachedConcreteFrontend.installer mode)pre(st_decls st)=inr out)in check.
    rewrite check;reflexivity.
  - intros[bound success];destruct(ExportC.parseChunks chunks)as[error|st]eqn:parse;[discriminate|].
    assert(same:ExportLocated.parseChunks chunks=inr st).
    { apply(ExportLocated.accepted_iff ExportLocated.addressSpace chunks st ExportLocated.address_positive).
      split;assumption. }
    rewrite same.
    destruct(CachedConcreteFrontend.prepared mode pins pre(st_decls st))as[error|next]eqn:check.
    + change(CachedBytePipeline.prepared mode pins(CachedConcreteFrontend.installer mode)pre(st_decls st)=inl error)in check.
      rewrite check in success;discriminate.
    + change(CachedBytePipeline.prepared mode pins(CachedConcreteFrontend.installer mode)pre(st_decls st)=inr next)in check.
      rewrite check in success;inversion success;reflexivity.
Qed.
End SourceGuardedFrontend.
Print Assumptions SourceGuardedFrontend.accepted_iff.
