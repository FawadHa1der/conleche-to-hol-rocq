(** Rich rule construction preserves constructor identity and every scalar
    field while decoding all nested literal strings in the rule RHS. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC AguaLFrontUtf8Syntax
 AguaLFrontUtf8Declarations AguaLFrontUtf8State.
Import ListNotations ScanTypes AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontUtf8State.
Unset Implicit Arguments.
Module AguaLFrontRichRule.
Theorem rich_rule_value raw rich record name rhs:
 Utf8State raw rich->table_get(st_names raw)(ruleCtor record)=Some name->
 table_get(st_exprs raw)(ruleRhs record)=Some rhs->
 exists decoded,ExportC.ruleOf(ExportC.stateLk rich)record=inr decoded/\
 decodeRule(mkRecRule name(ruleNfields record)0 FirePlain rhs false false)=Some decoded.
Proof.
 intros[Names Levels Exprs Decls]Name Rhs.
 destruct(utf8_table_get _ _ Exprs(ruleRhs record)rhs Rhs)as[rhs'[RichRhs Decode]].
 exists(mkRecRule name(ruleNfields record)0 FirePlain rhs' false false);split.
 - cbv beta iota zeta delta[ExportC.ruleOf ExportC.stateLk ExportC.name ExportC.expr ExportC.lookup].
   rewrite <-Names,Name;cbn[ExportC.bind];rewrite RichRhs;reflexivity.
 - unfold decodeRule;cbn[rr_rhs rr_ctor rr_nfields rr_ctorParams rr_fire rr_k rr_eta];rewrite Decode;reflexivity.
Qed.
End AguaLFrontRichRule.
Print Assumptions AguaLFrontRichRule.rich_rule_value.
