(** Every actual guarded frontend error has its concrete source diagnostic.
    The port-only missing cases are excluded by reconstruction and parsing. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Frontend ScanTypes Scan ExportC ExportLocated ExportDiagnosticRender ExportReconstructionErrors ScanAllStringValidity.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ExportDiagnosticTotal.
Definition Rendered{A}(r:ExportLocated.Result A):Prop:=match r with
 |inl e=>exists d,ExportDiagnosticRender.render e=Some d|inr _=>True end.
Lemma reconstruction n error:ExportReconstructionErrors.Allowed error->
 exists d,ExportDiagnosticRender.render(ExportLocated.Located n None error)=Some d.
Proof.
 destruct error as[p|p|p|tag rest];cbn[ExportReconstructionErrors.Allowed];intro Valid;try contradiction.
 - destruct p;try contradiction;eexists;reflexivity.
 - eexists;reflexivity.
 - eexists;reflexivity.
Qed.
Theorem line st n input:Rendered(ExportLocated.line st n input).
Proof.
 pose proof(ScanAllStringValidity.scanRecord input)as Valid;unfold ExportLocated.line.
 destruct(Scan.scanRecord input)as[record rest|tag rest]eqn:Scanned.
 - pose proof(ExportReconstructionErrors.apply_line st record Valid)as Safe.
   destruct(ExportC.applyLine st record)as[error|next];[apply reconstruction;exact Safe|exact I].
 - eexists;reflexivity.
Qed.
Lemma bind_rendered{A B}(r:ExportLocated.Result A)(f:A->ExportLocated.Result B):
 Rendered r->(forall a,Rendered(f a))->Rendered(ExportLocated.bind r f).
Proof. destruct r;cbn[Rendered ExportLocated.bind];auto. Qed.
Lemma finish st carry n:Rendered(ExportLocated.finish st carry n).
Proof. destruct carry;[exact I|apply line]. Qed.
Lemma feed input st carry n:Rendered(ExportLocated.feed st carry n input).
Proof.
 revert st carry n;induction input as[|b rest IH];intros;cbn[ExportLocated.feed];[exact I|].
 destruct(b=?10);[apply bind_rendered;[apply line|intro;apply IH]|apply IH].
Qed.
Lemma chunks input limit st carry n total:Rendered(ExportLocated.chunks limit st carry n total input).
Proof.
 revert limit st carry n total;induction input as[|b rest IH];intros;cbn[ExportLocated.chunks].
 - apply finish.
 - destruct(limit<=?total+List.length b);[eexists;reflexivity|].
   apply bind_rendered;[apply feed|intros[[next tail]number];apply IH].
Qed.
Theorem parsed_bytes input:Rendered(ExportLocated.parseBytes input).
Proof.
 unfold ExportLocated.parseBytes,ExportLocated.parseBytesAt.
 destruct(ExportLocated.addressSpace<=?List.length input);[eexists;reflexivity|].
 unfold ExportLocated.finished;apply bind_rendered;[apply feed|intros[[st carry]n];apply finish].
Qed.
Theorem parsed_chunks input:Rendered(ExportLocated.parseChunks input).
Proof. apply chunks. Qed.
Theorem failure_message input error:ExportLocated.parseChunks input=inl error->exists d,
 ExportDiagnosticRender.render error=Some d /\
 ExportDiagnosticRender.class d=ExportLocated.classification error /\
 ExportDiagnosticRender.line d=ExportLocated.position error.
Proof.
 intro Run;pose proof(parsed_chunks input)as Total;rewrite Run in Total.
 destruct Total as[d Render];exists d;split;[assumption|split].
 - eapply ExportDiagnosticRender.classification;exact Render.
 - eapply ExportDiagnosticRender.line_number;exact Render.
Qed.
End ExportDiagnosticTotal.
Print Assumptions ExportDiagnosticTotal.parsed_bytes.
Print Assumptions ExportDiagnosticTotal.failure_message.
