package main

import (
	"fmt"
	"os"
	"path/filepath"
	"syscall"
)

func initMain(args []string) error {
	if len(args) == 0 {
		return fmt.Errorf("init requires a verifier command")
	}
	argv := append([]string{"python3", "-m", "proofci"}, args...)
	return syscall.Exec("/usr/bin/python3", argv, os.Environ())
}

func main() {
	if filepath.Base(os.Args[0]) == "init" {
		if err := initMain(os.Args[1:]); err != nil {
			fmt.Fprintln(os.Stderr, "lazyfs init:", err)
			os.Exit(1)
		}
	}
	if len(os.Args) < 2 {
		fmt.Fprintln(os.Stderr, "usage: lazyfs chunk|mount ...")
		os.Exit(2)
	}
	var err error
	switch os.Args[1] {
	case "chunk":
		err = chunkMain(os.Args[2:])
	case "mount":
		err = mountMain(os.Args[2:])
	case "init":
		err = initMain(os.Args[2:])
	default:
		err = fmt.Errorf("unknown command %q", os.Args[1])
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, "lazyfs:", err)
		os.Exit(1)
	}
}
