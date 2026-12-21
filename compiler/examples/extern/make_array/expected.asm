	.att_syntax
	.text
	.p2align	5
	.global	run_make_array
	.type	run_make_array, %function
run_make_array:
	movq	%rsp, %rax
	leaq	-72(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, 64(%rsp)
	movq	%rdi, %rsi
	movq	$0, %rax
	movq	%rax, (%rsp)
	movq	%rax, 8(%rsp)
	movq	%rax, 16(%rsp)
	movq	%rax, 24(%rsp)
	movq	%rax, 32(%rsp)
	movq	%rax, 40(%rsp)
	movq	%rax, 48(%rsp)
	movq	%rax, 56(%rsp)
	movq	%rsp, %rdi
	call	make_array_len_8
	movq	$0, %rax
	movq	(%rsp), %rcx
	addq	%rcx, %rax
	movq	8(%rsp), %rcx
	addq	%rcx, %rax
	movq	16(%rsp), %rcx
	addq	%rcx, %rax
	movq	24(%rsp), %rcx
	addq	%rcx, %rax
	movq	32(%rsp), %rcx
	addq	%rcx, %rax
	movq	40(%rsp), %rcx
	addq	%rcx, %rax
	movq	48(%rsp), %rcx
	addq	%rcx, %rax
	movq	56(%rsp), %rcx
	addq	%rcx, %rax
	movq	64(%rsp), %rsp
	ret
	.ident	"Jasmin Compiler @VERSION@"
	.section	".note.GNU-stack", "", %progbits
