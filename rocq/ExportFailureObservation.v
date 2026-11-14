(** Observable failure equality retains the source tag, reconstructed error
    payload, line and byte column. Only the auxiliary scanner suffix is erased. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ScanTypes ExportC ExportLocated ExportDiagnosticRender ExportFastDiagnostic.
Unset Implicit Arguments.
Module ExportFailureObservation.
Definition failure(reason:ExportLocated.Failure):ExportLocated.Failure:=match reason with
 |ExportLocated.Located number column(ExportC.ScanFailure tag _)=>
   ExportLocated.Located number column(ExportC.ScanFailure tag nil)
 |_=>reason end.
Definition result{A}(r:ExportLocated.Result A):ExportLocated.Result A:=match r with
 |inl reason=>inl(failure reason)|inr value=>inr value end.
Definition column(reason:ExportLocated.Failure):option nat:=match reason with
 |ExportLocated.Located _ position _=>position|ExportLocated.SizeFailure=>None end.
Theorem render:forall reason,ExportFastDiagnostic.render(failure reason)=ExportFastDiagnostic.render reason.
Proof.
 intros[number position reason|];[destruct reason as[p|p|p|tag tail]|];reflexivity.
Qed.
Theorem classification:forall reason,ExportLocated.classification(failure reason)=ExportLocated.classification reason.
Proof. intros[number position[p|p|p|tag tail]|];reflexivity. Qed.
Theorem line:forall reason,ExportLocated.position(failure reason)=ExportLocated.position reason.
Proof. intros[number position[p|p|p|tag tail]|];reflexivity. Qed.
Theorem byte:forall reason,column(failure reason)=column reason.
Proof. intros[number position[p|p|p|tag tail]|];reflexivity. Qed.
Theorem observable:forall left right,failure left=failure right->
 ExportFastDiagnostic.render left=ExportFastDiagnostic.render right/\
 ExportLocated.classification left=ExportLocated.classification right/\
 ExportLocated.position left=ExportLocated.position right/\column left=column right.
Proof.
 intros left right Equal;split;[rewrite <-(render left),<-(render right),Equal;reflexivity|].
 split;[rewrite <-(classification left),<-(classification right),Equal;reflexivity|].
 split;[rewrite <-(line left),<-(line right),Equal;reflexivity|rewrite <-(byte left),<-(byte right),Equal;reflexivity].
Qed.
Theorem tag:forall leftLine leftColumn leftTag leftTail rightLine rightColumn rightTag rightTail,
 failure(ExportLocated.Located leftLine leftColumn(ExportC.ScanFailure leftTag leftTail))=
 failure(ExportLocated.Located rightLine rightColumn(ExportC.ScanFailure rightTag rightTail))->
 leftTag=rightTag/\leftLine=rightLine/\leftColumn=rightColumn.
Proof. intros;inversion H;auto. Qed.
End ExportFailureObservation.
Print Assumptions ExportFailureObservation.observable.
