(** Clearing source IDs before user input retains the parsed prelude rows.
    A subsequent source fold appends user declarations after that exact prefix. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC AguaLFrontAllFileRecord AguaLFrontUtf8State AguaLFrontUtf8Declarations.
Import ListNotations AguaLFrontAllFileRecord AguaLFrontUtf8State AguaLFrontUtf8Declarations.
Unset Implicit Arguments.
Module AguaLFrontPreludePrefix.
Definition prependDeclarations prefix st:=
 mkStateD(st_names st)(st_levels st)(st_exprs st)(prefix++st_decls st).
Definition prependResult prefix(result:ExportC.Result StateD):=match result with
 |inl error=>inl error|inr st=>inr(prependDeclarations prefix st)end.
Lemma prepend_lookup prefix st:ExportC.stateLk(prependDeclarations prefix st)=ExportC.stateLk st.
Proof. reflexivity. Qed.
Theorem prepend_apply_line prefix st line:
 ExportC.applyLine(prependDeclarations prefix st)line=prependResult prefix(ExportC.applyLine st line).
Proof.
 destruct line as[i nr|i lr|i er|dr| |];cbn[ExportC.applyLine];try rewrite prepend_lookup.
 - cbn[prependDeclarations st_names];destruct(ExportC.nameOf(ExportC.stateLk st)nr);cbn[ExportC.bind prependResult];[reflexivity|].
   unfold ExportC.fresh;destruct(table_bound(st_names st)i);reflexivity.
 - cbn[prependDeclarations st_levels];unfold ExportC.fresh;destruct(table_bound(st_levels st)i);cbn[ExportC.bind prependResult];[reflexivity|].
   destruct(ExportC.levelOf(ExportC.stateLk st)lr);reflexivity.
 - cbn[prependDeclarations st_exprs];unfold ExportC.fresh;destruct(table_bound(st_exprs st)i);cbn[ExportC.bind prependResult];[reflexivity|].
   destruct(ExportC.exprOf(ExportC.stateLk st)er);reflexivity.
 - destruct(ExportC.declOf(ExportC.stateLk st)dr);cbn[ExportC.bind prependResult prependDeclarations st_names st_levels st_exprs st_decls];[reflexivity|].
   rewrite <-app_assoc;reflexivity.
 - reflexivity.
 - reflexivity.
Qed.
Theorem prepend_apply_lines prefix st records:
 applyAllFileLines(prependDeclarations prefix st)records=prependResult prefix(applyAllFileLines st records).
Proof.
 revert st;induction records as[|record rest IH];intro st;cbn[applyAllFileLines prependResult];[reflexivity|].
 rewrite prepend_apply_line;destruct(ExportC.applyLine st(allFileScanLine record));cbn[prependResult];[reflexivity|exact(IH s)].
Qed.
Definition resetSourceDeclarations declarations:=prependDeclarations declarations StateD_init.
Theorem reset_source_names declarations:st_names(resetSourceDeclarations declarations)=st_names StateD_init.
Proof. reflexivity. Qed.
Theorem reset_source_levels declarations:st_levels(resetSourceDeclarations declarations)=st_levels StateD_init.
Proof. reflexivity. Qed.
Theorem reset_source_expressions declarations:st_exprs(resetSourceDeclarations declarations)=[].
Proof. reflexivity. Qed.
Theorem reset_source_declarations declarations:st_decls(resetSourceDeclarations declarations)=declarations.
Proof. unfold resetSourceDeclarations,prependDeclarations;cbn[st_decls StateD_init];apply app_nil_r. Qed.
Theorem prepend_utf8 raw rich prefixRaw prefixRich:
 Utf8State raw rich->Forall2(fun x y=>AguaLFrontUtf8Declarations.decodeDeclaration x=Some y)prefixRaw prefixRich->
 Utf8State(prependDeclarations prefixRaw raw)(prependDeclarations prefixRich rich).
Proof.
 intros[Names Levels Exprs Decls]Prefix;constructor;cbn[prependDeclarations st_names st_levels st_exprs st_decls];try assumption.
 apply Forall2_app;assumption.
Qed.
End AguaLFrontPreludePrefix.
Print Assumptions AguaLFrontPreludePrefix.prepend_apply_lines.
