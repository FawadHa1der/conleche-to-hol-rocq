(** The actual pinned prelude is parsed before the memoized input frontend.
    A prelude failure remains distinct from input parsing/checking failure. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportC CachedBytePipeline CachedConcreteFrontend
  SourcePreludeBytes SourcePreludeParse.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePreludeFrontend.
Local Opaque ExportC.parseChunks SourcePreludeBytes.chunks.
Inductive Failure:=PreludeFailure(reason:ExportC.Failure)|InputFailure(reason:CachedBytePipeline.Failure).
Definition builtinPreludeE : ExportC.Result(list Declaration):=
  match ExportC.parseChunks SourcePreludeBytes.chunks with
  |inl error=>inl error|inr st=>inr(st_decls st)end.
Definition run mode pins chunks : Failure+Env:=
  match builtinPreludeE with
  |inl error=>inl(PreludeFailure error)
  |inr pre=>match CachedConcreteFrontend.run mode pins pre chunks with
    |inl error=>inl(InputFailure error)|inr out=>inr out end end.
Theorem builtin_parsed:builtinPreludeE=inr SourcePreludeParse.declarations.
Proof. unfold builtinPreludeE;rewrite SourcePreludeParse.parsed_exact;reflexivity. Qed.
Local Opaque SourcePreludeParse.declarations.
End SourcePreludeFrontend.
Print Assumptions SourcePreludeFrontend.builtin_parsed.
