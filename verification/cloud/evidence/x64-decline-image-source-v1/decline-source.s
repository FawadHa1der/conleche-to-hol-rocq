ca_start:
movq $6253472382992, %rax
cmpq %rax, %r9
jb ca_drv_decline
movq $6253472382976, %rax
addq %r8, %rax
movq %r15, (%rax)
popq %r11
movq %r11, 8(%rax)
movq %r8, %r15
movq $6253472382976, %r9
call ca_start_a0
cmpq $0, %rdx
jne ca_drv_done
movq $-9223372036854775808, %rcx
cmpq %rcx, %rax
jb ca_drv_done
subq %rcx, %rax
movq %rax, %rdx
movq $0, %rsi
movq %r15, %r8
call ca_check_seq
ca_drv_done:
movq %rax, %rcx
movq $6253472382976, %rax
addq %r15, %rax
movq 8(%rax), %rsi
movq (%rax), %r15
movq %rcx, %rax
pushq %rsi
ret
ca_drv_decline:
movq $0, %rax
movq $1, %rdx
ret
