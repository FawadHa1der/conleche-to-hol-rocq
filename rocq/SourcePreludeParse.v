(** The exact pinned NDJSON prelude reconstructs eleven declarations using
    the complete source parser, including its final empty newline record. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC SourcePreludeBytes.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePreludeParse.
Definition parsed : ExportC.Result StateD :=
  Eval vm_compute in ExportC.parseChunks SourcePreludeBytes.chunks.
Definition state : StateD := match parsed with inr st=>st|inl _=>StateD_init end.
Definition declarations : list Declaration := st_decls state.
Theorem parsed_exact:ExportC.parseChunks SourcePreludeBytes.chunks=inr state.
Proof. vm_compute;reflexivity. Qed.
Theorem eleven_declarations:length declarations=11.
Proof. vm_compute;reflexivity. Qed.
Theorem lines_exact:splitLines SourcePreludeBytes.bytes=SourcePreludeBytes.lines++[[]].
Proof. vm_compute;reflexivity. Qed.
End SourcePreludeParse.
Print Assumptions SourcePreludeParse.parsed_exact.
