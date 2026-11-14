(** Actual modular Fast parsing, actual source chunk control, pinned-prelude
    reconstruction, and the concrete memoized checker in one executable path. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver ExportFastGuard
 SourcePreludeBytes SourcePreludeParse SourceFastPrelude CachedPending CachedImmediate CachedBlockTail CoreKnot SourcePreparation.
Unset Implicit Arguments.
Module SourceFastFrontend.
Local Opaque CoreKnot.checkFuel.
Local Opaque ExportFastDriver.parseBytes ExportFastDriver.parseChunks SourcePreludeBytes.bytes
 SourcePreludeParse.declarations SourcePreludeParse.state ExportLocated.addressSpace.
Inductive Failure:=PreludeFailure(reason:ExportLocated.Failure)
 |ParseFailure(reason:ExportLocated.Failure)|CheckFailure(reason:CachedPending.Failure).
Definition declarationsOf(result:ExportLocated.Result StateD):ExportLocated.Result(list Declaration):=
 match result with
 |inl reason=>inl reason|inr st=>inr(st_decls st)end.
Definition builtinPreludeE:ExportLocated.Result(list Declaration):=
 declarationsOf(ExportFastDriver.parseBytes SourcePreludeBytes.bytes).
Definition prepared mode pins pre ds:=CachedImmediate.declarations mode pins
 (CachedBlockTail.checkBlock mode CoreKnot.checkFuel)(SourcePreparation.prepare pre ds).
Definition checkResult(result:CachedPending.Failure+Env):Failure+Env:=match result with
 |inl reason=>inl(CheckFailure reason)|inr out=>inr out end.
Definition parseResult mode pins pre(result:ExportLocated.Result StateD):Failure+Env:=match result with
 |inl reason=>inl(ParseFailure reason)
 |inr st=>checkResult(prepared mode pins pre(st_decls st))end.
Definition preludeResult mode pins chunks(result:ExportLocated.Result(list Declaration)):Failure+Env:=match result with
 |inl reason=>inl(PreludeFailure reason)
 |inr pre=>parseResult mode pins pre(ExportFastDriver.parseChunks chunks)end.
Definition run mode pins chunks:Failure+Env:=preludeResult mode pins chunks builtinPreludeE.
Theorem builtin_parsed:builtinPreludeE=inr SourcePreludeParse.declarations.
Proof. unfold builtinPreludeE;rewrite SourceFastPrelude.parsed;reflexivity. Qed.
Theorem accepted:forall mode pins chunks out,run mode pins chunks=inr out->
 length(concatBytes chunks)<ExportLocated.addressSpace/\
 exists st,ExportFastDriver.parseChunks chunks=inr st/\
 prepared mode pins SourcePreludeParse.declarations(st_decls st)=inr out.
Proof.
 intros mode pins chunks out accepted;unfold run in accepted;rewrite builtin_parsed in accepted.
 cbn[preludeResult]in accepted;unfold parseResult in accepted.
 destruct(ExportFastDriver.parseChunks chunks)as[reason|st]eqn:parsed;[discriminate|].
 unfold checkResult in accepted.
 destruct(prepared mode pins SourcePreludeParse.declarations(st_decls st))as[reason|final]eqn:checked;[discriminate|].
 inversion accepted;subst final;split;[eapply ExportFastGuard.accepted;exact parsed|exists st;auto].
Qed.
End SourceFastFrontend.
Print Assumptions SourceFastFrontend.accepted.
